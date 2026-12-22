import Formalizations.UniversalNull.MatchCountable

/-! The quantile map transports all Borel probabilities and preserves the order of the separating cuts. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)
variable (ff : fn f D P) (qf : Quantile_d pairs P C μ ν f)

include hw py ma mb cc qf in
theoremₛ quantile_push : Push_d pairs w P P f μ ν := by
  refine ⟨qf.1,?_⟩
  obtainₛ E,cut := ⟪X ∈ 𝒫(P) | Laws.match_sat_l(P,f,μ,ν,X)⟫
  have subC : M.MemberSubset C E := fun K kc =>
    (cut _).mpr ⟨((cc _).mp kc).1.1,match_cut Z hw py ma mb cc qf kc⟩
  have dy : Dynkin_d pairs w P E := by
    refine ⟨subC _ (full_cut hw cc),fun _ h => ((cut _).mp h).1,?_,?_⟩
    · intro X hx Y hy sub U diff
      exact (cut _).mpr ⟨fun x h => ((cut X).mp hx).1 x ((diff x).mp h).1,
        match_diff Z hw ma mb qf.1 ((cut X).mp hx).2 ((cut Y).mp hy).2 sub diff⟩
    intro F fe cnt rise U un
    refine (cut _).mpr ⟨?_,match_rising Z hw ma mb cnt rise un
      (fun _ h => ((cut _).mp (fe _ h)).2)⟩
    intro x xu
    obtain ⟨X,xf,xx⟩ := (un _).mp xu
    exact ((cut _).mp (fe _ xf)).1 x xx
  exact fun _ bor => ((cut _).mp (cut_induction Z hw py cc dy subC bor)).2

section
variable (M : Structure.{u})
set_predicate BelowCuts_d / belowCuts_m (C x y) in M :=
  ⟪∀ K ∈ C, y ∈ K → x ∈ K⟫
set_predicate Ordered_d / ordered_m (C f) in M :=
  ⟪∀ x y u v, entry_sat_l(x,u,f) → entry_sat_l(y,v,f) → BelowCuts_d(C,x,y) → BelowCuts_d(C,u,v)⟫
end

theoremₛ quantile_order (q : Quantile_d pairs P C μ ν f) : Ordered_d M C f := by
  intro x y u v xu yv le K kc vk
  apply ((q.2 _ _ xu).2 _ kc).mpr
  rcases ((q.2 _ _ yv).2 _ kc).mp vk with e | ⟨r,kr,L,lc,lt,yl⟩
  · exact .inl e
  exact .inr ⟨r,kr,L,lc,lt,le _ lc yl⟩

include Z hw cc in
theoremₛ compare_points (x y : M.Domain) : BelowCuts_d M C x y ∨ BelowCuts_d M C y x := by
  by_cases le : BelowCuts_d M C x y
  · exact .inl le
  refine .inr fun K kc xk => Classical.byContradiction fun yk => le ?_
  intro L lc yl
  rcases chain Z hw ((cc _).mp kc) ((cc _).mp lc) with sub|sub
  · exact sub _ xk
  exact (yk (sub _ yl)).elim

include hw cc in
theoremₛ compare_pre (p : fn f P P) (ord : Ordered_d M C f) (kc : M.mem K C)
    (a : Pre_d M P f K A) : M.MemberSubset K A ∨ M.MemberSubset A K := by
  by_cases ka : M.MemberSubset K A
  · exact .inl ka
  refine .inr fun x xa => Classical.byContradiction fun xk => ka ?_
  obtain ⟨_,v,vk,xv⟩ := (a _).mp xa
  intro y yk
  obtain ⟨u,_,yu⟩ := p.2.2 y (((cc _).mp kc).1.1 y yk)
  have le := (compare_points Z hw cc y x).resolve_right fun h => xk (h _ kc yk)
  exact (lookup Z p a yu).mpr (ord _ _ _ _ yu xv le _ kc vk)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
