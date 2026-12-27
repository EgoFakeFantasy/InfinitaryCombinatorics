import Formalizations.CHBracket.StrongPointwise
import MatrixCH
import LongModels

/-!
# Counting edge names over a CH ground

Over a CH ground the second uncountable cardinal is closed under
countable powers. Edge forcing adds at least this many distinct reals
and the dense reading codes supply the matching upper bound.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


set_predicate Diagonal_d / diagonal_m (x y) in S :=
  ⟪kpair_sat_l(y,x,x)⟫

include Z in
theorem diagonal (h : S.IsCartesianProduct (pairing Z) J c c) :
    S.CardinalLessOrEqual (pairing Z) c J := by
  let ρ := Definable.nilEnv c
  let φ : BinarySchema 0 := { code := closedₛ diagonal_m (.bound 1) .newest }
  have read x y : φ.denote ρ x y ↔ Diagonal_d (S := S) x y :=
    readₛ diagonal_sat_l Z.1 ((ρ.push x).push y) (.bound 1) .newest
  obtain ⟨F,f,u⟩ := ZFC.uniformize_formula_l (pairing Z) Z φ ρ (X := c) (Y := J) (by
    intro i t
    obtain ⟨p,v⟩ := (pairing Z).total i i
    exact ⟨_,(h _).mpr ⟨_,t,_,t,v⟩,(read i p).mpr v⟩)
  exact ⟨F,f,fun x y p a b =>
    (kpair_injective_l S ((read x p).mp (u _ _ a)) ((read y p).mp (u _ _ b))).1⟩

include Z in
theorem board_ch (h : GroundCH_d (pairing Z) w k c P)
    (j : S.IsCartesianProduct (pairing Z) J c c)
    (spec : Cohen_spec_d (pairing Z) J B R) : Nonempty (Board S w k c J B R) := by
  obtain ⟨hw,one,two,_⟩ := h
  have two : S.IsHartogsNumber (pairing Z) c k := two
  obtain ⟨v,hv,O,_,cc,_⟩ := cohen_spec_forcing_l S Z spec
  obtain ⟨w',o,l,Y,X,hw',ho,hl,hy,hx,fn,_,le⟩ := spec
  have e := hw.eq_l Z.1 hv
  subst v
  have e := hw.eq_l Z.1 hw'
  subst w'
  have t : NextCard_d (pairing Z) k c :=
    ⟨two.isCardinal (ZFC.models_zf_l Z) _,(successor_facts Z hw one two).2.1,
      fun i u => (two.2 i (two.1.mem u)).mp u⟩
  exact ⟨⟨Z,hw,one,next_number Z t,j,o,l,X,Y,ho,hl,hy,hx,fn,le,O,cc⟩⟩

variable {M : Board S w k c J B R} {g : S.Domain → Prop}
namespace View
variable (V : View M g)

theorem upper_ch (h : GroundCH_d (pairing M.z) w k c P)
    {Q : (M.ext g).Domain} (q : (M.ext g).IsPowerSetOf Q (V.e w)) :
    (M.ext g).CardinalLessOrEqual (pairing V.z) Q (V.e c) := by
  have z := ZFC.models_zf_l M.z
  obtain ⟨T,sp⟩ := ZF.exists_functionSpace z (pairing M.z) w c
  obtain ⟨f,u⟩ := (Matrix.ch_power M.z h sp).2.symm z _
  have pw := h.2.2.2.1
  exact proper_continuum_of_codes M.z M.hw pw
    (fun _ _ j t => le_comp z (Matrix.sequence_codes M.z M.hw M.inf sp pw M.size j t) ⟨f,u.1⟩)
    (fun p a => ⟨p,below_refl_l M.order a
      (fun e => KP.mem_irrefl_d (ZF.modelsKP z) B (e ▸ a)),a⟩) M.order
    (ccc_proper_l M.order M.z M.hw M.ccc) V.gen V.base V.z V.e V.check V.full V.inj V.nat q

theorem reals (spec : Cohen_spec_d (pairing M.z) J B R) :
    ∃ Q, (M.ext g).IsPowerSetOf Q (V.e w) ∧
      (M.ext g).CardinalLessOrEqual (pairing V.z) (V.e c) Q := by
  have z := ZFC.models_zf_l M.z
  obtain ⟨v,hv,_,_,_,result⟩ := cohen_spec_forcing_l S M.z spec
  have e := M.hw.eq_l M.z.1 hv
  subst v
  obtain ⟨_,b,hb,j,_,_,chk,_,_,Q,F,pw,f,_⟩ := result g V.gen
  have agree : j = V.e := by
    funext a
    symm
    exact (gval_check_map_l M.order z V.gen V.base V.e V.check a (j a)).mp
      ((gval_check_map_l M.order z V.gen hb j chk a (j a)).mpr rfl)
  subst j
  obtain ⟨i,u⟩ := diagonal M.z M.edges
  exact ⟨Q,pw,ZF.exists_compositionInjection (ZFC.models_zf_l V.z) (pairing V.z)
    (image_injection_l V.e V.inj V.full u) f⟩

include V in
theorem positive_ch (h : GroundCH_d (pairing M.z) w k c P)
    (spec : Cohen_spec_d (pairing M.z) J B R) : (M.ext g).Models Joint.positive := by
  obtain ⟨Q,u,a⟩ := V.reals spec
  have z := ZFC.models_zf_l V.z
  have bg : Background_d (pairing V.z) (V.e w) (V.e k) (V.e c) Q :=
    ⟨V.nat,⟨V.first.isCardinal z _,V.first.not_cardinalLessOrEqual (ZF.modelsKP z),
      fun i t => (V.first.2 i (V.first.1.mem t)).mp t⟩,
      ⟨V.second.1,V.second.2.1,fun _ t => ZF.cardinal_succ_bound_l _ z V.second t⟩,
      u,V.second.1,ZF.equinumerous_of_cardinalLessOrEqual z _ a (V.upper_ch h u)⟩
  refine Joint.positive_iff.mpr ⟨V.z,(Joint.both_iff _ _).mpr ⟨?_,?_⟩⟩
  · exact (at_env _ (V.e w)).mpr ((continuumTwo_sat_l (pairing V.z) V.z.1 _).mpr
      ⟨_,_,_,_,bg⟩)
  apply (Unordered.strong_at z).mpr
  exact (at_env _ (V.e w)).mpr ((strong_sat_l (pairing V.z) V.z.1 _).mpr
    ⟨_,_,_,bg.1,bg.2.1,bg.2.2.1,V.rainbow⟩)

end View

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
