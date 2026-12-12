use crate::upstream::{BabyBearExt2, BabyBearExt4, BabyBearExt6, BabyBearField};

pub type BaseField = BabyBearField;
pub type Ext2Field = BabyBearExt2;
pub type Ext4Field = BabyBearExt4;
pub type Ext6Field = BabyBearExt6;

pub type BF = BaseField;
pub type E2 = Ext2Field;
// The kernel ABI retains its e4 suffix for six-limb BabyBear elements.
pub type E4 = Ext6Field;
pub const EXT_WORDS: usize = size_of::<E4>() / size_of::<BF>();
const _: () = assert!(EXT_WORDS == 6 && align_of::<E4>() == 8);
pub type E6 = Ext6Field;
