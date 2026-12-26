import NativeArrayCache
import NativeAnchors
set_option autoImplicit false
namespace V33.Pinned.Anchors
open RetainedEpilogue.Unified NC4.Sidecar.Setup

def fastTables := arrayCacheBy machine blake Whir.joinHash Seed.get

theorem fast_eq : fastTables = tables := by
  unfold fastTables
  rw [arrayCacheBy_eq]
  rfl

theorem read_eq (q : Query) : sibling fastTables q = sibling tables q := by
  rw [fast_eq]

#print axioms fast_eq
#print axioms read_eq
end V33.Pinned.Anchors
