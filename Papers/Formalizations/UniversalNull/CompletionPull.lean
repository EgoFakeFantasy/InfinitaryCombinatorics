import Formalizations.UniversalNull.FactorBridge

/-! Recover a two-step generic from every generic of its completion.
The principal-value graph is the occurrence map of the inverse order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable (dst : Cond_order_d M C S C) (hc : M.mem c C)
    (high : ∀ p, M.mem p C → ent p c S)
    (reg : Regular_d M C S B O z) (alg : BooleanZF.Cba_d pairs B O z)

include Z dst reg hc high in
theoremₛ completion_principal :
    ∃ F, fn F C B ∧ Reg_map_d M C S C B O z F ∧ (∀ U, ent c U F ↔ U = C) ∧
      ∀ p U, ent p U F → Rpr_d C S C p U := by
  obtainₛ H,_rel,law := ⟪p,x ∈ C | entry_sat_l(x,p,S)⟫ using pairs
  have occ : Occurrences_d M C S C S H := by
    refine ⟨fun p hp => ⟨p,hp,(law p p).mpr ⟨hp,hp,dst.refl p hp⟩⟩,?_,?_,?_⟩
    · intro p hp q hq pq x hx px
      exact (law q x).mpr ⟨hq,hx,dst.trans x p q hx hp hq ((law p x).mp px).2.2 pq⟩
    · rintro p hp q hq x hx y hy px qy ⟨d,dx,dy⟩
      exact ⟨d,⟨dx.1,dx.2.1,dst.trans d x p dx.1 hx hp dx.2.2 ((law p x).mp px).2.2⟩,
        dst.trans d y q dx.1 hy hq dy ((law q y).mp qy).2.2⟩
    intro E dense x hx
    obtain_dep ⟨p,hp,pe,px⟩ := dense x hx
    exact ⟨p,hp,px,p,hp,pe,(law p p).mpr ⟨hp,hp,dst.refl p hp⟩⟩
  obtain_dep ⟨F,ff,read⟩ := occurrence_map Z dst reg C H
  refine ⟨F,ff,occurrence_regular Z dst reg occ ff read,
    occurrence_top Z dst occ ff read dst hc high,?_⟩
  intro p U pu
  obtain ⟨hp,cl⟩ := (read p U).mp pu
  refine ⟨(reg.1 U).mp (ff.output_mem_of_pairMember pu),
    occurrence_mem dst cl hp ((law p p).mpr ⟨hp,hp,dst.refl p hp⟩),?_⟩
  intro Y op py x xu
  obtain ⟨hx,dense⟩ := (cl x).mp xu
  apply op.2.2 x hx (properC hx)
  intro y yx
  obtain_dep ⟨r,ry,v,hv,pv,rv⟩ := dense y yx
  exact ⟨r,ry,op.2.1 p r hp ⟨ry.1,ry.2.1,
    dst.trans r v p ry.1 hv hp rv ((law p v).mp pv).2.2⟩ py⟩

include Z dst reg alg in
theoremₛ recover_completion (ff : fn F C B) (map : Reg_map_d M C S C B O z F)
    (top : ∀ U, ent c U F ↔ U = C) (pr : ∀ p U, ent p U F → Rpr_d C S C p U)
    {Λ : M.Domain → Prop} (g : Generic_d M B O z Λ) :
    let Ψ := Pull_generic_d M F Λ
    Generic_d M C S C Ψ ∧ Λ = (fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y) := by
  have ord := boolean_order Z alg
  have memC := ff.output_mem_of_pairMember ((top C).mpr rfl)
  obtain_dep ⟨Y,gy⟩ := g.inhabited
  have hy := (g.proper Y gy).1
  have gc := g.upward Y C gy memC ((reg.2.2 Y C).mpr
    ⟨hy,memC,fun p h => (((reg.1 Y).mp hy).1 p h).1⟩)
  have gen := reg_generic_l dst ord zf map g ⟨c,C,(top C).mpr rfl,gc⟩
  have gen' := generic_completion Z dst reg gen
  have sub U (h : M.mem U B ∧ ∃ x, Pull_generic_d M F Λ x ∧ M.mem x U) : Λ U := by
    obtain_dep ⟨hu,p,⟨X,px,gx⟩,pu⟩ := h
    exact g.upward X U gx hu ((reg.2.2 X U).mpr ⟨ff.output_mem_of_pairMember px,hu,
      (pr p X px).2.2 U ((reg.1 U).mp hu) pu⟩)
  refine ⟨gen,funext fun U => propext ⟨?_,sub U⟩⟩
  intro gu
  have hu := (g.proper U gu).1
  exact (gen'.mem_iff_compatible_l zf ord hu).mpr fun X h =>
    (g.mem_iff_compatible_l zf ord hu).mp gu X (sub X h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
