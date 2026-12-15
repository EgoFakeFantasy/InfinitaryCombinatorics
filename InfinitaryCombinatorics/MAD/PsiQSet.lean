import InfinitaryCombinatorics.MAD.PsiNormal
import InfinitaryCombinatorics.MAD.Analytic
import InfinitaryCombinatorics.Invariants.Category
import Mathlib.Topology.GDelta.Basic

/-!
# Q-sets and normal family spaces

Hernández-Hernández and Hrušák, *Q-sets and normality of Ψ-spaces*,
Propositions 2.1–2.2 and Theorem 1.1 (a) ↔ (b). We use actual subspaces
of Cantor space. The equivalence for a fixed family uses the family of
finite initial segments. A general family is only used in one direction.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal MADTheory Invariants.Cichon
variable {A : Set (Set ℕ)} {X : Set (ℕ → Bool)}

/-- Q-sets are required to be uncountable here. -/
def QSet (X : Set (ℕ → Bool)) := ¬ X.Countable ∧ ∀ U : Set X, IsGδ U

/-- On the subspace of rows, membership in a selected subfamily is an
infinite hit on the partitioner, a countable intersection of open tests. -/
theorem normal_presentation {Y : Type} [TopologicalSpace Y] (ha : ADFamily A)
    (hn : NormalSpace (PsiSpace A)) (p : Y → A) (hi : Function.Injective p)
    (ho : ∀ n, IsOpen {y | n ∈ (p y).val}) (U : Set Y) : IsGδ U := by
  obtain ⟨D,hd⟩ := normal_iff_partitioners.mp hn (p '' U)
  let V (m : ℕ) := {y | ∃ n ∈ D, m ≤ n ∧ n ∈ (p y).val}
  have op (m) : IsOpen (V m) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro y ⟨n,h,l,e⟩
    exact ⟨_,fun _ h' => ⟨n,h,l,h'⟩,ho n,e⟩
  have eq : U = ⋂ m, V m := by
    ext y
    constructor
    · intro hy
      have inf : ((p y).val ∩ D).Infinite := by
        apply ((ha.1 _ (p y).property).diff (hd.1 _ (mem_image_of_mem p hy))).mono
        exact (fun _ h => ⟨h.1,Classical.byContradiction fun e => h.2 ⟨h.1,e⟩⟩)
      refine mem_iInter.mpr fun m => ?_
      obtain ⟨n,h,l⟩ := inf.exists_notMem_finite (finite_lt_nat m)
      exact ⟨n,h.2,not_lt.mp l,h.1⟩
    · intro hy
      by_contra he
      have hf := hd.2 (p y) (fun h => he ((hi.mem_set_image).mp h))
      obtain ⟨m,hm⟩ := hf.bddAbove
      obtain ⟨n,h,l,e⟩ := mem_iInter.mp hy (m+1)
      exact l.not_gt (Nat.lt_succ_of_le (hm ⟨e,h⟩))
  rw [eq]
  exact IsGδ.iInter_of_isOpen op

/-- The repository's Bool characteristic-function encoding. -/
noncomputable def rowEquiv (A : Set (Set ℕ)) : adCodes A ≃ A where
  toFun x := ⟨{n | x.val n = true},x.property⟩
  invFun a := by
    classical
    refine ⟨fun n => decide (n ∈ a.val),?_⟩
    simp [adCodes]
  left_inv x := by
    apply Subtype.ext
    funext n
    simp
  right_inv a := by
    apply Subtype.ext
    ext n
    simp

theorem normal_codes (ha : ADFamily A) (hn : NormalSpace (PsiSpace A))
    (U : Set (adCodes A)) : IsGδ U := by
  apply normal_presentation ha hn (rowEquiv A) (rowEquiv A).injective _ U
  intro n
  exact (isOpen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply n).comp (continuous_subtype_val (p := (adCodes A).Mem)))

theorem normal_qSet (ha : ADFamily A) (hn : NormalSpace (PsiSpace A))
    (hu : ¬ A.Countable) : QSet (adCodes A) := by
  refine ⟨fun h => hu ?_,normal_codes ha hn⟩
  rw [← le_aleph0_iff_set_countable,← mk_congr (rowEquiv A)]
  exact le_aleph0_iff_set_countable.mpr h

namespace Branch
abbrev Real := ℕ → Bool

def code (x : Real) (n : ℕ) : ℕ := Encodable.encode (PiNat.res x n)

def row (x : Real) : Set ℕ := range (code x)

def family (X : Set Real) := row '' X

theorem code_eq {x y : Real} {m n : ℕ} (h : code x n = code y m) :
    n = m ∧ y ∈ PiNat.cylinder x n := by
  have he : PiNat.res x n = PiNat.res y m := Encodable.encode_injective h
  have e := congrArg List.length he
  simp only [PiNat.res_length] at e
  subst m
  rw [PiNat.cylinder_eq_res]
  exact ⟨rfl,he.symm⟩

theorem same_row {x y : Real} {n : ℕ} : code x n ∈ row y ↔ y ∈ PiNat.cylinder x n := by
  constructor
  · rintro ⟨k,h⟩
    exact (code_eq h.symm).2
  · intro h
    rw [PiNat.cylinder_eq_res] at h
    exact ⟨n,congrArg Encodable.encode h⟩

theorem infinite (x) : (row x).Infinite :=
  infinite_range_of_injective (fun _ _ e => (code_eq e).1)

theorem separated {x y : Real} (h : x ≠ y) : (row x ∩ row y).Finite := by
  obtain ⟨d,hd⟩ := cylinder_inside (isClosed_singleton (x := y)).isOpen_compl
    (show x ∈ ({y} : Set Real)ᶜ from h)
  apply ((finite_lt_nat d).image (code x)).subset
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  refine ⟨n,?_,rfl⟩
  exact lt_of_not_ge fun l => hd (PiNat.cylinder_anti _ l (same_row.mp hn)) rfl

theorem injective : Function.Injective row := by
  intro x y e
  by_contra h
  exact infinite x ((separated h).subset fun _ hx => ⟨hx,e ▸ hx⟩)

theorem ad (X : Set Real) : ADFamily (family X) := by
  constructor
  · rintro _ ⟨x,_,rfl⟩
    exact infinite x
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ ne
    exact separated fun e => ne (congrArg row e)

theorem card (X : Set Real) : #(family X) = #X := mk_image_eq injective

def pack (x : X) : family X := ⟨row x.val,mem_image_of_mem _ x.property⟩

theorem pack_bijective : Function.Bijective (pack (X := X)) := by
  constructor
  · intro x y e
    exact Subtype.ext (injective (congrArg Subtype.val e))
  · rintro ⟨_,x,h,rfl⟩
    exact ⟨⟨x,h⟩,rfl⟩

theorem open_digit (n : ℕ) : IsOpen {x : X | n ∈ (pack x).val} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨m,rfl⟩
  exact ⟨_,fun y hy => same_row.mpr hy,
    (PiNat.isOpen_cylinder _ x.val m).preimage continuous_subtype_val,
    PiNat.self_mem_cylinder _ _⟩

/-- All the finitely many rival closed classes with smaller priority
have disappeared by some level along x. -/
theorem clear_prefix (U : ℕ → Set X) (ho : ∀ i, IsOpen (U i))
    {x : X} (hx : ∀ i, x ∈ U i) (m : ℕ) :
    ∃ d, ∀ n ≥ d, ∀ y : X, code x.val n ∈ row y.val → ∀ i < m, y ∈ U i := by
  have op : IsOpen (⋂ i ∈ Finset.range m, U i) := isOpen_biInter_finset (fun i _ => ho i)
  obtain ⟨V,hV,eq⟩ := isOpen_induced_iff.mp op
  have xv : x.val ∈ V := show x ∈ Subtype.val ⁻¹' V from eq.symm ▸
    (show x ∈ ⋂ i ∈ Finset.range m, U i from mem_iInter₂.mpr fun i _ => hx i)
  obtain ⟨d,hd⟩ := cylinder_inside hV xv
  refine ⟨d,fun n l y hy i hi => ?_⟩
  have mem : y ∈ Subtype.val ⁻¹' V := hd (PiNat.cylinder_anti _ l (same_row.mp hy))
  rw [eq] at mem
  exact mem_iInter₂.mp mem i (Finset.mem_range.mpr hi)

/-- Least closed-class index wins; ties go to the positive side. -/
theorem normal_of_gdelta (h : ∀ U : Set X, IsGδ U) :
    NormalSpace (PsiSpace (family X)) := by
  apply normal_iff_partitioners.mpr
  intro B
  let S := pack ⁻¹' B
  obtain ⟨U,hu,e⟩ := (h S).eq_iInter_nat
  obtain ⟨V,hv,f⟩ := (h Sᶜ).eq_iInter_nat
  let D := {k | ∃ i, (∃ y : X, y ∉ V i ∧ k ∈ row y.val) ∧
    ∀ j < i, ∀ y : X, k ∈ row y.val → y ∈ U j}
  refine ⟨D,?_,?_⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := pack_bijective.2 a
    have hx : x ∈ S := ha
    have q : x ∉ ⋂ i, V i := by rw [← f]; exact not_not.mpr hx
    simp only [mem_iInter,not_forall] at q
    obtain ⟨i,hi⟩ := q
    obtain ⟨d,hd⟩ := clear_prefix U hu (x := x) (mem_iInter.mp (e ▸ hx)) i
    apply ((finite_lt_nat d).image (code x.val)).subset
    rintro _ ⟨⟨n,rfl⟩,hn⟩
    refine ⟨n,show n < d from lt_of_not_ge fun l => hn ⟨i,⟨x,hi,⟨n,rfl⟩⟩,?_⟩,rfl⟩
    exact fun j hj y hy => hd n l y hy j hj
  · intro a ha
    obtain ⟨x,rfl⟩ := pack_bijective.2 a
    have hx : x ∈ Sᶜ := ha
    have q : x ∉ ⋂ i, U i := by rw [← e]; exact hx
    simp only [mem_iInter,not_forall] at q
    obtain ⟨j,hj⟩ := q
    obtain ⟨d,hd⟩ := clear_prefix V hv (x := x) (mem_iInter.mp (f ▸ hx)) (j+1)
    apply ((finite_lt_nat d).image (code x.val)).subset
    rintro _ ⟨⟨n,rfl⟩,i,⟨y,hy,he⟩,h'⟩
    refine ⟨n,show n < d from lt_of_not_ge fun l => ?_,rfl⟩
    rcases lt_or_ge j i with lt|le
    · exact hj (h' j lt x ⟨n,rfl⟩)
    · exact hy (hd n l y he i (Nat.lt_succ_of_le le))

theorem normal_iff :
    NormalSpace (PsiSpace (family X)) ↔ ∀ U : Set X, IsGδ U :=
  ⟨fun h => normal_presentation (ad X) h pack pack_bijective.1 open_digit,normal_of_gdelta⟩

theorem qSet_iff (hu : ¬ X.Countable) :
    QSet X ↔ NormalSpace (PsiSpace (family X)) :=
  ⟨fun h => normal_iff.mpr h.2,fun h => ⟨hu,normal_iff.mp h⟩⟩

end Branch

/-- Exact cardinal version, with a real normal Ψ-space on the left. -/
theorem normal_iff_qSet_card {κ : Cardinal.{0}} (hk : ℵ₀ < κ) :
    (∃ A, ADFamily A ∧ NormalSpace (PsiSpace A) ∧ #A = κ) ↔
      ∃ X, QSet X ∧ #X = κ := by
  constructor
  · rintro ⟨A,ha,hn,e⟩
    have hu : ¬ A.Countable := fun h => hk.not_ge
      (e.symm.trans_le (le_aleph0_iff_set_countable.mpr h))
    exact ⟨adCodes A,normal_qSet ha hn hu,(mk_congr (rowEquiv A)).trans e⟩
  · rintro ⟨X,h,e⟩
    exact ⟨Branch.family X,Branch.ad X,Branch.normal_of_gdelta h.2,(Branch.card X).trans e⟩

theorem exists_normal_iff_qSet :
    (∃ A, ADFamily A ∧ NormalSpace (PsiSpace A) ∧ ¬ A.Countable) ↔
      ∃ X, QSet X := by
  constructor
  · rintro ⟨A,ha,hn,hc⟩
    exact ⟨_,normal_qSet ha hn hc⟩
  · rintro ⟨X,h⟩
    refine ⟨Branch.family X,Branch.ad X,Branch.normal_of_gdelta h.2,?_⟩
    rw [← le_aleph0_iff_set_countable,Branch.card,le_aleph0_iff_set_countable]
    exact h.1

end InfinitaryCombinatorics.TBE.PsiSpace
