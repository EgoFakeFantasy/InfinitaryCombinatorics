import Formalizations.UniversalNull.LocalRatio

/-! Every positive part of an event over the base has a refinement
on which all further nonzero conditional frequencies have a common
positive lower bound. This is the support test needed at the generic. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o) (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (positive : Samples.Positive_d pairs w A o H F)

include hw src dst emb pan tr ultra in
theoremₛ lower_of_frequency (exhaust : Exhaust_d pairs w B S z L H F) (hc : M.mem c A)
    (aa : ent W a L) (ne : W ≠ z) (m : BooleanZF.Meet_d pairs A R c a d)
    (hl : M.mem l w) (heavy : Frequent_d pairs H F l d) :
    ∃ X, M.mem X B ∧ X ≠ z ∧ ent X W S ∧
      ∃ n, M.mem n w ∧ Stable_d pairs B S z L H F n c X := by
  have hb := emb.function.input_mem_of_pairMember aa
  let k : Mesh Z hw := ⟨l,hl⟩
  let n := (k+k).val
  apply Classical.byContradiction
  intro no
  obtainₛ E,cut := ⟪X ∈ B | entry_sat_l(X,W,S) ∧ ∃ x, entry_sat_l(X,x,L) ∧
    ¬ often_sat_l(H,F,n,c,x)⟫ using pairs
  have dense P (pb : M.mem P B) (pn : P ≠ z) (pw : ent P W S) :
      ∃ X, M.mem X E ∧ X ≠ z ∧ ent X P S := by
    apply Classical.byContradiction
    intro miss
    refine no ⟨P,pb,pn,pw,n,(k+k).mem,?_⟩
    intro X xb xn xp x xx
    exact Classical.byContradiction fun h => miss
      ⟨X,(cut X).mpr ⟨xb,src.order.trans _ _ _ xb pb hb xp pw,x,xx,h⟩,xn,xp⟩
  have add X (hx : M.mem X E) Y (hy : M.mem Y E)
      (dis : BooleanZF.Meet_d pairs B S X Y z) T (join : BooleanZF.Join_d pairs B S X Y T) :
      M.mem T E := by
    obtain ⟨_,xw,x,xx,lx⟩ := (cut X).mp hx
    obtain ⟨_,yw,y,yy,ly⟩ := (cut Y).mp hy
    obtain ⟨t,_,tt⟩ := emb.function.2.2 T join.1
    exact (cut T).mpr ⟨join.1,(join.2 _ hb).mpr ⟨xw,yw⟩,t,tt,
      low_add Z hw src dst emb pan tr ultra (k+k) xx yy tt dis join lx ly⟩
  obtain ⟨X,hx,Y,yb,dis,join,small⟩ := exhaust W hb ne E
    (fun _ h => ((cut _).mp h).1) (fun _ h => ((cut _).mp h).2.1) dense add n (k+k).mem
  obtain ⟨_,_,x,xx,lx⟩ := (cut X).mp hx
  obtain ⟨y,_,yy⟩ := emb.function.2.2 _ yb
  exact lx (keep_mass Z hw src dst emb pan tr ultra k hc xx yy aa dis join m heavy (small _ yy))

include hw src dst emb pan tr ultra positive in
theoremₛ dense_lower (exhaust : Exhaust_d pairs w B S z L H F) (hc : M.mem c A)
    (aa : ent W a L) (cmp : Cmp_d M A R o c a) :
    ∃ X, M.mem X B ∧ X ≠ z ∧ ent X W S ∧
      ∃ n, M.mem n w ∧ Stable_d pairs B S z L H F n c X := by
  have hb := emb.function.input_mem_of_pairMember aa
  have ha := emb.function.output_mem_of_pairMember aa
  obtain ⟨d,m⟩ := dst.meet c a hc ha
  have nz := (boolean_cmp_meet_l zf dst.toBoolean_d m).mp cmp
  have ne : W ≠ z := by
    intro e
    have az := emb.function.1.2 _ _ _ (e ▸ aa) emb.zero
    obtain ⟨_,da⟩ := BooleanZF.meet_bounds_d pairs dst.order m
    exact nz (dst.order.antisymm _ _ m.1 dst.bot_mem (az ▸ da) (dst.bot_le _ m.1))
  obtain ⟨l,hl,heavy⟩ := positive d m.1 nz
  exact lower_of_frequency Z hw src dst emb pan tr ultra exhaust hc aa ne m hl heavy

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
