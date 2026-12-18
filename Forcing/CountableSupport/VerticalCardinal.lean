import VerticalMaps

/-! Small supports in full matrices, including singular bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SupportsMaps_d / supportsMaps_m (w b S L) in M using I :=
  ⟪∀ μ, Formula.satisfies_isInfiniteCardinal_iff(w,μ) → ∃ Y, Supports_d(μ,S,Y) ∧
    ∀ F G i D V N f, Cell_d(L,S,F,G) → entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
      Formula.satisfies_cardinalLessOrEqual_iff(N,μ) → name_sat_l(D,f) →
      MapReader_d(Y,L,i,b,D,V,f,N)⟫

theoremₛ bound_maps (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (pow : M.IsPowerSetOf X S) (mat : Grid_d pairs w b δ X L)
    (exec : Executed_d pairs w b δ L) : SupportsMaps_d pairs w b S L := by
  intro μ inf
  obtain_dep ⟨θ,ht⟩ := ZF.exists_hartogsNumber zf pairs μ
  obtain_dep ⟨Y,supp,cv,dir⟩ := supports Z hw inf ht pow
  refine ⟨Y,supp,?_⟩
  intro F G i D V N f crown hd hv size nf
  have sys := ((mat.2.2.1 S F G).mp crown).2.1
  have id' := (sys.conditions.2.2 i).mpr ⟨D,hd⟩
  have dense := direct Z mat crown cv hw (active_of_executed Z Y exec) id'
  have cc : ChainAt_d pairs θ D V := by
    intro A ant
    obtain_dep ⟨u,hu⟩ := (exec S F G crown).2.2 i D V hd hv A ant
    obtain_dep ⟨v,hv⟩ := inf.2
    exact (short_iff Z ht inf.1.1).mpr (ZF.exists_compositionInjection zf pairs hu hv)
  exact uniform_maps Z mat crown cv hd hv dense nf enum onto ht.1 dir cc
    ((short_iff Z ht inf.1.1).mpr size)

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate SupportLaw_d / supportLaw_m () in M using I, hE :=
  ⟪∀ w b δ S X L, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(X,S) →
    Grid_d(w,b,δ,X,L) → Executed_d(w,b,δ,L) → SupportsMaps_d(w,b,S,L)⟫

noncomputable def supportLaw : Sentence := ⟨supportLaw_m,supportLaw_m_freeClosed⟩

/-- In a fully executed ccc matrix of all subplans, every name of
a map on a ground domain of size ≤ μ into a ground set is read on
at most μ entries of the plan. No regularity or CH is needed. -/
theoremₛ derives_support : Derives ZFC supportLaw := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (supportLaw_sat_l I C.1 η).mpr fun _ _ _ _ _ _ => bound_maps C enum onto

end Matrix
end InfinitaryCombinatorics.CountableSupport
