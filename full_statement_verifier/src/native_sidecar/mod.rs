//! NC4 transports the native unified statement. Only words determined by the
//! verifier's current transcript or an exact setup cap can be omitted.
extern crate alloc;
extern crate std;

mod setup;
mod sparse;

use alloc::vec::Vec;
use verifier_common::{
    errors::DebugErrorCreator,
    field::{
        baby_bear::{base::BabyBearField as F, ext6::BabyBearExt6 as Ext},
        Field, FieldExtension, PrimeField,
    },
    non_determinism_source::{NonDeterminismSource, U32WordNonDeterminismSource},
};

const HEADER: &[u8; 4] = b"NC\x0c\x04";
const MAX_WORDS: usize = (2 << 20) / 4;
type Verified = ([u32; 16], [u32; 4]);

/// The same verifier walk drives both directions. The exporter checks every
/// omitted word against the original before discarding it.
struct Stream<'a, const ENCODE: bool> {
    input: core::slice::Iter<'a, u32>,
    retained: Vec<u32>,
    expanded: usize,
    valid: bool,
}

impl<'a, const ENCODE: bool> Stream<'a, ENCODE> {
    fn new(words: &'a [u32]) -> Self {
        Self {
            input: words.iter(),
            retained: Vec::new(),
            expanded: 0,
            valid: true,
        }
    }

    fn implicit(&mut self, words: &[u32]) {
        self.expanded += words.len();
        if ENCODE {
            for w in words {
                self.valid &= self.input.next() == Some(w);
            }
        }
    }

    fn replay(words: &'a [u32]) -> Option<(Verified, Vec<u32>)> {
        // Generated checks can assert. Keep all partial verifier state inside
        // the unwind boundary so neither public entry point can return it.
        std::panic::catch_unwind(|| {
            let mut stream = Self::new(words);
            let result = crate::native140::verify_unified_circuit_recursion_layer::<
                _,
                DebugErrorCreator,
                false,
            >(&mut stream)
            .ok()?;
            (stream.valid && stream.input.len() == 0 && stream.expanded <= MAX_WORDS)
                .then_some((result, stream.retained))
        })
        .ok()?
    }
}

impl<const ENCODE: bool> U32WordNonDeterminismSource for Stream<'_, ENCODE> {
    fn read_word(&mut self) -> u32 {
        self.expanded += 1;
        let Some(&word) = self.input.next() else {
            self.valid = false;
            return 0;
        };
        if ENCODE {
            self.retained.push(word);
        }
        word
    }

    fn cached_sibling(
        &mut self,
        cap: &[u32],
        depth: usize,
        level: usize,
        sibling: usize,
    ) -> Option<[u32; 8]> {
        let digest = setup::sibling(cap, depth, level, sibling)?;
        self.implicit(&digest);
        Some(digest)
    }
}

impl<const ENCODE: bool> NonDeterminismSource<F> for Stream<'_, ENCODE> {
    fn read_field_element(&mut self) -> F {
        let word = self.read_word();
        let element = F::from_raw_repr_with_reduction(word);
        self.valid &= element.as_u32_raw_repr() == word;
        element
    }

    fn sumcheck_coefficients(&mut self, mut claim: Ext, weight: Option<Ext>) -> Option<[F; 24]> {
        // The round checks weight * (p(0) + p(1)) == claim. If weight is
        // zero the last coefficient is unconstrained by this equation, so
        // transmit it. The ordinary check and commitment still run below.
        if let Some(w) = weight {
            if w.is_zero() {
                return None;
            }
            if w != Ext::ONE {
                claim.mul_assign(&w.inverse()?);
            }
        }
        let mut words = [F::ZERO; 24];
        let n = if weight.is_some() { 18 } else { 12 };
        for (i, chunk) in words[..n].as_chunks_mut::<6>().0.iter_mut().enumerate() {
            *chunk = core::array::from_fn(|_| self.read_field_element());
            let term = <Ext as FieldExtension<F>>::from_coeffs(*chunk);
            claim.sub_assign(&term);
            if i == 0 {
                claim.sub_assign(&term);
            }
        }
        let tail = <Ext as FieldExtension<F>>::into_coeffs(claim);
        self.implicit(&tail.map(|x| x.as_u32_raw_repr()));
        words[n..n + 6].copy_from_slice(&tail);
        Some(words)
    }
}

/// Emit a self-contained sidecar for the two built-in setup caps.
pub fn encode(words: &[u32]) -> Option<Vec<u8>> {
    if words.is_empty() || words.len() > MAX_WORDS {
        return None;
    }
    let (_, retained) = Stream::<true>::replay(words)?;
    let packed = sparse::pack(&retained);
    if packed.is_empty() || packed.len() + HEADER.len() > MAX_WORDS * 4 {
        return None;
    }
    let mut wire = Vec::with_capacity(HEADER.len() + packed.len());
    wire.extend_from_slice(HEADER);
    wire.extend_from_slice(&packed);
    Some(wire)
}

/// Recover and verify in one pass. Callers must also enforce the settlement
/// profile's recursion counts and bind both digests to their statement.
pub fn verify(wire: &[u8]) -> Option<Verified> {
    if !(9..=MAX_WORDS * 4).contains(&wire.len()) {
        return None;
    }
    let words = sparse::unpack(wire.strip_prefix(HEADER)?)?;
    let (verified, _) = Stream::<false>::replay(&words)?;
    Some(verified)
}

#[test]
fn coefficient_recovery_preserves_zero_weight_rounds() {
    let words = [1; 24];
    let mut stream = Stream::<true>::new(&words);
    assert!(stream
        .sumcheck_coefficients(Ext::ZERO, Some(Ext::ZERO))
        .is_none());
    assert_eq!(stream.input.len(), words.len());
    assert!(stream.retained.is_empty());
}

#[test]
fn incomplete_statement_returns_failure() {
    let words = [0; 32];
    let mut wire = HEADER.to_vec();
    wire.extend(sparse::pack(&words));
    assert!(verify(&wire).is_none());
    assert!(encode(&words).is_none());
}
