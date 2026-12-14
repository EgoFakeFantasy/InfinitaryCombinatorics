import InfinitaryCombinatorics.Forcing.StemDigit

/-! Separate two coordinate names by deciding an earlier digit
without changing the later stem, then appending a larger digit. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop} (C : Presentation I R)

theorem differ (large : Stem.AllowsLarge R) {i j : I} (lt : i < j) (p : C.Poset) :
    ∃ q ≤ p, ∃ n a b, a < b ∧ cone q ≤ C.real i n a ∧ cone q ≤ C.real j n b := by
  let n := C.len j p
  obtain ⟨u,l,hu⟩ := C.extend large i p (n+1)
  obtain ⟨r,rp,ru,eq⟩ := C.graft C.final_eq j p (cond (C.earlier j) (raw u))
    ((C.projection j).mono l)
  have sub : (C.earlier j).le (raw r) (raw u) := ru
  rw [C.earlier_eq] at sub
  have h : n < C.len i r := hu.trans (sub i lt).1
  let a := C.read i r n h
  have hit : cone r ≤ C.real i n a :=
    PrefixNames.decides (D := fun _ => ℕ) (C.len i) (C.read i) h
  obtain ⟨m,hm⟩ := C.append large j r
  obtain ⟨q,qr,_,v⟩ := hm (max m a + 1) (Nat.lt_succ_of_le (le_max_left _ _))
  have e : C.len j r = n := congrArg (fun c : Cell I => c.1.1) eq
  rw [e] at v
  exact ⟨q,qr.trans rp,n,a,_,Nat.lt_succ_of_le (le_max_right _ _),(cone_mono qr).trans hit,v⟩

theorem distinct (large : Stem.AllowsLarge R) {i j : I} (ne : i ≠ j) :
    (⨅ n, relationValue (· = ·) (C.real i n) (C.real j n)) = ⊥ := by
  apply cone_dense.detect
  rintro _ ⟨p,rfl⟩ l
  rcases ne.lt_or_gt with lt | lt
  · obtain ⟨q,w,n,a,b,ab,x,y⟩ := C.differ large lt p
    exact ab.ne (relationValue.decide (cone_pos q) x y
      ((cone_mono w).trans (l.trans (iInf_le _ n))))
  obtain ⟨q,w,n,a,b,ab,x,y⟩ := C.differ large lt p
  exact ab.ne' (relationValue.decide (cone_pos q) y x
    ((cone_mono w).trans (l.trans (iInf_le _ n))))

def ContinuumValue :=
  ChainCondition ℵ₁ C.Algebra ∧ (∀ i, PartitionName (C.real i)) ∧
  (∀ i j, i ≠ j → (⨅ n, relationValue (· = ·) (C.real i n) (C.real j n)) = ⊥) ∧
  #(ℕ → ℕ → C.Algebra) ≤ #I ∧
  ∀ (J : Type), #J < #I → ∀ v : J → I → C.Algebra,
    PartitionName v → (⨅ i, ⨆ j, v j i) = ⊥

theorem continuum (large : Stem.AllowsLarge R) (unc : ℵ₀ < #I)
    (pow : #I ^ ℵ₀ = #I) : C.ContinuumValue := by
  have cc := (knaster C.final_eq).ccc.completion
  exact ⟨cc,C.partition large,fun _ _ ne => C.distinct large ne,name_count C.final_eq unc.le pow,
    fun _ small _ hv => cc.noCollapse isRegular_aleph_one (aleph_one_le_iff.mpr unc) small hv⟩

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
