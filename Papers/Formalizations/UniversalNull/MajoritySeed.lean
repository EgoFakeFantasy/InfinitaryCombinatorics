import Formalizations.UniversalNull.FillHalf
import Formalizations.UniversalNull.DominantCell
import Formalizations.UniversalNull.DenseRectangles
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.OpenPart

/-! A uniform majority condition for the source of a compression move. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Robust_d / robust_m (w P B R b X U j q) in M using Λ :=
  ⟪∀ r ∈ B, entry_sat_l(r,q,R) → ∀ I J, twoParts_sat_l(U,I,J) →
    CantorMass.clopen_sat_l(w,P,I) → CantorMass.clopen_sat_l(w,P,J) →
    CantorMass.tiny_sat_l(w,j,J) → hasMajority_sat_l(B,R,b,w,X,I,r)⟫

include hw py enum onto stage in
/-- One ground condition works for every sufficiently small clopen deletion.
A dense set of counterexamples would put one such deletion inside the chosen filter. -/
theoremₛ robust_tube (hx : M.mem X D) (nz : X ≠ z) :
    ∃ U j q, DyadicBox_d M w P U ∧ M.mem j w ∧ M.mem q B ∧ Robust_d pairs w P B R b X U j q := by
  obtain_dep ⟨ord,_,_,_,_,names,_,step,_,_,_,_,_,_,_,reg,_⟩ := stage
  obtain_dep ⟨x,xc,xx⟩ := positive_member Z reg hx nz
  obtain_dep ⟨p,s,xp,sw,hp,_⟩ := (step.conditions x).mp xc
  obtain_dep ⟨Ω,g,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := g.upward p b gp step.base hp.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
    (show Name_d M B s from ⟨W,sw,step.closed⟩)
  have hs := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,p,s,xc,gp,xp,vs⟩
  have rand := read_full_random Z ord g e hw py names inj all hp.1 gp va vt vp
  have power := rand.2.1.1
  have dense := ((checked_law Z ez e inj all hw py).2 _ power).1
  obtain_dep ⟨U,box,_,u',exp,maj⟩ := dominant_cell Z hw py ez e inj all rand hs
    (CantorMass.full hw P) (fun y h => dense.2 y (((rand.1 _).mp hs).1.1 y h))
  obtain_dep ⟨j,hj,stable⟩ := stable_majority Z hw py ez e inj all power
    ((majority_iff ez power exp).mpr maj.1)
  apply Classical.byContradiction
  intro no
  obtainₛ G,cut := ⟪r ∈ B | ∃ I J, twoParts_sat_l(U,I,J) ∧
    CantorMass.clopen_sat_l(w,P,I) ∧ CantorMass.clopen_sat_l(w,P,J) ∧
    CantorMass.tiny_sat_l(w,j,J) ∧ ¬ hasMajority_sat_l(B,R,b,w,X,I,r)⟫ using pairs
  obtain_dep ⟨q,gq,qg⟩ := g.meets b gb G (by
    intro y yb
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨U,j,y,box,hj,yb.1,?_⟩
    intro r hr ry I J part ci cj tiny
    exact Classical.byContradiction fun miss => bad
      ⟨r,⟨hr,Insertion.proper Z hr,ry⟩,(cut r).mpr ⟨hr,I,J,part,ci,cj,tiny,miss⟩⟩)
  obtain_dep ⟨_,I,J,part,ci,cj,tiny,miss⟩ := (cut q).mp qg
  obtain_dep ⟨r,gr,wit⟩ := (witness_in_fiber Z ord step reg g hx e check (U := I)).mpr
    ⟨s',⟨x,p,s,xx,gp,xp,vs⟩,stable I J part ci cj tiny⟩
  obtain_dep ⟨d,gd,dr,dq⟩ := g.directed _ _ gr gq
  have hd := (g.proper _ gd).1
  exact miss ⟨d,hd,dq,witness_down ord (g.proper _ gr).1 hd dr wit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
