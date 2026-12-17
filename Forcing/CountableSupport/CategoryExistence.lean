import CategoryBase

/-! Existence and the two vertical inequalities for the meager ideal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open InternalRelation WidthCoding

theoremₛ cover_unbounded (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (h : Cover_d M w S N A) : Unbounded_d M w S N A :=
  (union_test h.1 (show M.IsUnionOf N A from by
    intro f
    exact ⟨h.2 f,fun ⟨X,hx,fx⟩ => (h.1 X hx).1 f fx⟩)).mpr (proper Z hw space.1 space.2)

theoremₛ add_le_cov (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ha : Add_d pairs w S N a) (hc : Cov_d pairs w S N c) : a = c ∨ M.mem a c := by
  obtain_dep ⟨A,cap,cover⟩ := hc.2.1
  have h : (inclusion M w S N).dual.Minimum pairs a := minimum_iff.mpr ha
  exact h.le Z hc.1.1 ⟨A,cap,cover_unbounded Z hw space cover⟩

theoremₛ non_le_cof (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (hn : Non_d pairs w S N n) (hc : Cof_d pairs w S N c) : n = c ∨ M.mem n c := by
  obtain_dep ⟨D,mem⟩ := ideal Z w S N
  obtain_dep ⟨a,fa,id⟩ := identity_map Z mem
  let ρ := Definable.nilEnv N
  let φ : BinarySchema 0 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
  have rel X x : φ.denote ρ X x ↔ ¬ M.mem x X := Iff.rfl
  obtain_dep ⟨b,fb,out⟩ := select_map Z φ ρ mem
    (X := D) (Y := N) (Q := fun x => M.mem x N) (fun _ => Iff.rfl) rel (by
    intro X hx
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨R,dense,miss⟩ := hx.2
    exact proper Z hw space.1 space.2 ⟨R,dense,fun x hx =>
      miss x (Classical.byContradiction fun ne => no ⟨x,hx,ne⟩)⟩)
  have red : (membership M w S N).dual.Reduces (inclusion M w S N) pairs := by
    refine ⟨a,b,fa,fb,?_⟩
    intro X Y A x _ _ xy ax sub inside
    exact out A x ax (sub x (id X Y xy ▸ inside))
  exact red.le Z ((non_iff _).mp hn) (minimum_iff.mpr hc)

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate AddSize_d / addSize_m (w S N c) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ unbounded_sat_l(w,S,N,A)⟫

private set_predicate CovSize_d / covSize_m (w S N c) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ cover_sat_l(w,S,N,A)⟫

private set_predicate NonSize_d / nonSize_m (w S N c) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ positive_sat_l(w,S,N,A)⟫

private set_predicate CofSize_d / cofSize_m (w S N c) in M using I :=
  ⟪∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ base_sat_l(w,S,N,A)⟫
end

/-- All four cardinals exist without CH. The bounding ordinal for
the cofinality calculation is obtained from the codes. -/
theoremₛ existence (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P) :
    ∃ a v n k, Add_d pairs w S N a ∧ Cov_d pairs w S N v ∧
      Non_d pairs w S N n ∧ Cof_d pairs w S N k := by
  have small := size_bound Z hw py card space
  obtain_dep ⟨A,cap,cover⟩ := singletons Z hw space card.1.1 small
  have ha : ∃ X, M.CardinalLessOrEqual pairs X c ∧ Unbounded_d M w S N X :=
    ⟨A,cap,cover_unbounded Z hw space cover⟩
  have hv : ∃ X, M.CardinalLessOrEqual pairs X c ∧ Cover_d M w S N X := ⟨A,cap,cover⟩
  have hn : ∃ X, M.CardinalLessOrEqual pairs X c ∧ Positive_d M w S N X :=
    ⟨N,small,fun _ h => h,proper Z hw space.1 space.2⟩
  have hc := base_size Z hw space py card
  let ρ := (((Definable.nilEnv w).push w).push S).push N
  let φ : UnarySchema 3 := { code := closedₛ addSize_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ AddSize_d pairs w S N i :=
    readₛ addSize_sat_l pairs Z.1 (ρ.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,ha'⟩ := Characteristics.least_size Z (W := Unbounded_d M w S N) φ ρ read card.1.1 ha
  let φ : UnarySchema 3 := { code := closedₛ covSize_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ CovSize_d pairs w S N i :=
    readₛ covSize_sat_l pairs Z.1 (ρ.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨v,hv'⟩ := Characteristics.least_size Z (W := Cover_d M w S N) φ ρ read card.1.1 hv
  let φ : UnarySchema 3 := { code := closedₛ nonSize_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ NonSize_d pairs w S N i :=
    readₛ nonSize_sat_l pairs Z.1 (ρ.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨n,hn'⟩ := Characteristics.least_size Z (W := Positive_d M w S N) φ ρ read card.1.1 hn
  let φ : UnarySchema 3 := { code := closedₛ cofSize_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ CofSize_d pairs w S N i :=
    readₛ cofSize_sat_l pairs Z.1 (ρ.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨k,hc'⟩ := Characteristics.least_size Z (W := Base_d M w S N) φ ρ read card.1.1 hc
  exact ⟨a,v,n,k,ha',hv',hn',hc'⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
