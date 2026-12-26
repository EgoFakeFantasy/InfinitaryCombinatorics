import InfinitaryCombinatorics.Forcing.SacksFusion
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.ClopenBox

/-!
# Countable iterated Cantor addresses

The first real is separated out. The remaining reals are interleaved
according to a schedule on a countable linear order. Prefix equalities
of the *coordinates* and agreement on the first *bits* are distinct.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Filter Topology

abbrev X := Forcing.Sacks.Space
abbrev Z := X × X
abbrev Word (n : ℕ) := Fin n → Bool
abbrev WordCode := Σ n, Word n

def clip (n : ℕ) (x : X) : Word n := fun i => x i.val

def pad {n : ℕ} (w : Word n) : X := fun i => if h : i < n then w ⟨i,h⟩ else false

@[simp] theorem clip_pad {n : ℕ} (w : Word n) : clip n (pad w) = w := by
  funext i
  simp [clip,pad,i.isLt]

def Agree (n : ℕ) (x y : X) : Prop := ∀ i < n, x i = y i

namespace Agree
variable {n m : ℕ} {x y z : X}

@[refl] theorem refl (n : ℕ) (x : X) : Agree n x x := fun _ _ => rfl
@[symm] theorem symm (h : Agree n x y) : Agree n y x := fun i hi => (h i hi).symm
theorem trans (h : Agree n x y) (k : Agree n y z) : Agree n x z :=
  fun i hi => (h i hi).trans (k i hi)
theorem shorten (h : Agree n x y) (le : m ≤ n) : Agree m x y :=
  fun i hi => h i (hi.trans_le le)
theorem clip_eq (h : Agree n x y) : clip n x = clip n y :=
  funext fun i => h _ i.isLt
theorem of_clip (e : clip n x = clip n y) : Agree n x y :=
  fun i hi => congrFun e ⟨i,hi⟩

theorem cylinder (h : Agree n x y) : y ∈ PiNat.cylinder x n :=
  PiNat.mem_cylinder_iff.mpr h.symm
theorem of_cylinder (h : y ∈ PiNat.cylinder x n) : Agree n x y :=
  symm (PiNat.mem_cylinder_iff.mp h)

theorem pad_clip (n : ℕ) (x : X) : Agree n x (pad (clip n x)) :=
  of_clip (clip_pad _).symm

theorem nhds (x : X) (n : ℕ) : ∀ᶠ y in 𝓝 x, Agree n x y :=
  Filter.eventually_of_mem
    ((PiNat.isOpen_cylinder _ x n).mem_nhds (PiNat.self_mem_cylinder _ _))
    fun _ h => of_cylinder h

theorem inside {s : Set X} (h : s ∈ 𝓝 x) : ∃ m, ∀ y, Agree m x y → y ∈ s := by
  obtain ⟨_,⟨z,n,rfl⟩,hx,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp h
  exact ⟨n, fun _ hy => sub ((of_cylinder hx).trans hy).cylinder⟩

theorem two (x : X) (n : ℕ) : ∃ y : X, Agree n x y ∧ x ≠ y := by
  let y := Function.update x n (!x n)
  refine ⟨y,fun i hi => (Function.update_of_ne hi.ne _ _).symm,fun he => ?_⟩
  have h := congrFun he n
  simp [y] at h

theorem split {x y : X} (h : x ≠ y) : ∃ n, Agree n x y ∧ x n ≠ y n := by
  have e : ∃ n, x n ≠ y n := Function.ne_iff.mp h
  exact ⟨Nat.find e, fun _ hi => not_not.mp (Nat.find_min e hi), Nat.find_spec e⟩

end Agree

/-- Uniform control of finite output prefixes, with the same modulus for
the two input addresses. -/
theorem continuous_of_agree {f : Z → X}
    (h : ∀ n, ∃ m, ∀ a b : Z, Agree m a.1 b.1 → Agree m a.2 b.2 → Agree n (f a) (f b)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a s hs
  obtain ⟨n,hn⟩ := Agree.inside hs
  obtain ⟨m,hm⟩ := h n
  have h₁ := (continuous_fst.tendsto a).eventually (Agree.nhds a.1 m)
  have h₂ := (continuous_snd.tendsto a).eventually (Agree.nhds a.2 m)
  exact (h₁.and h₂).mono fun b hb => hn _ (hm a b hb.1 hb.2)

variable {I : Type} [LinearOrder I] {π : ℕ → I}

/-- Every coordinate gets infinitely many bits. -/
def Fair (π : ℕ → I) : Prop := ∀ i n, ∃ m ≥ n, π m = i

def Through (π : ℕ → I) (i : I) (x y : X) : Prop :=
  ∀ m, π m ≤ i → x m = y m

def Before (π : ℕ → I) (i : I) (x y : X) : Prop :=
  ∀ m, π m < i → x m = y m

/-- Continuous embedding which preserves and reflects agreement at every cut. -/
structure Iterated (π : ℕ → I) (J : Z → Z) : Prop where
  cont : Continuous J
  first : ∀ a b, (J a).1 = (J b).1 ↔ a.1 = b.1
  atCut : ∀ a b, a.1 = b.1 → ∀ i, Through π i (J a).2 (J b).2 ↔ Through π i a.2 b.2

namespace Iterated
variable {J L : Z → Z}

theorem injective (h : Iterated π J) : Function.Injective J := by
  intro a b e
  have ef := (h.first a b).mp (congrArg Prod.fst e)
  refine Prod.ext ef (funext fun m => ?_)
  exact (h.atCut a b ef (π m)).mp (fun i _ => congrFun (congrArg Prod.snd e) i) m le_rfl

theorem comp (h : Iterated π J) (l : Iterated π L) : Iterated π (J ∘ L) where
  cont := h.cont.comp l.cont
  first a b := (h.first _ _).trans (l.first a b)
  atCut a b e i := (h.atCut _ _ ((l.first a b).mpr e) i).trans (l.atCut a b e i)

theorem before (h : Iterated π J) (a b : Z) (he : a.1 = b.1) (i : I) :
    Before π i (J a).2 (J b).2 ↔ Before π i a.2 b.2 := by
  constructor
  · intro eq m hm
    exact (h.atCut a b he (π m)).mp (fun _ hj => eq _ (hj.trans_lt hm)) _ le_rfl
  · intro eq m hm
    exact (h.atCut a b he (π m)).mpr (fun _ hj => eq _ (hj.trans_lt hm)) _ le_rfl

end Iterated

/-- Local constancy off the first-coordinate diagonal. -/
def Reads {D : Type*} (f : Z → Z → D) : Prop :=
  ∀ a b, a.1 ≠ b.1 → ∃ n, ∀ a' b' : Z,
    Agree n a.1 a'.1 → Agree n a.2 a'.2 → Agree n b.1 b'.1 → Agree n b.2 b'.2 →
      f a' b' = f a b

/-- Previous history agrees at the first split of the two first reals. -/
def Match (a b : Z) : Prop := ∃ n, Agree n a.1 b.1 ∧ a.1 n ≠ b.1 n ∧ Agree n a.2 b.2

theorem Match.symm {a b : Z} (h : Match a b) : Match b a := by
  obtain ⟨n,hn,ne,hw⟩ := h
  exact ⟨n,hn.symm,ne.symm,hw.symm⟩

end InfinitaryCombinatorics.Formalizations.CHBracket
