import Formalizations.UniversalNull.DiagonalMap
import Formalizations.UniversalNull.OccurrenceHom

/-! A sample Boolean value is the least regular open set containing
every witnessing rectangle. This also applies to nonprincipal opens
in the label completion. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (dom : ∀ p x, ent p x H → M.mem p T)
    (name : Birth.RuleName_d M c T C H t) (nt : Name_d M C t)
    (hit : Bv_hit_d C S C c t U Y) (op : Ropen_d C S C Y)

include Z enum onto dst hc high dom name nt hit op

theoremₛ hit_includes (hu : M.mem p U) (hx : M.mem x C) (px : ent p x H) : M.mem x Y := by
  apply op.2.2 x hx (properC hx)
  intro y yx
  obtain_dep ⟨Ω,gen,gy⟩ := internal_generic_l dst enum onto yx.1 yx.2.1
  have gx := gen.upward y x gy hx yx.2.2
  obtain_dep ⟨v,gv,vy⟩ := (truth_of_occurrence Z dst hc high dom name nt hit gen).mpr
    ⟨p,hu,x,gx,px⟩
  obtain_dep ⟨a,ga,ay,av⟩ := gen.directed y v gy gv
  have ha := gen.proper a ga
  exact ⟨a,⟨ha.1,ha.2,ay⟩,op.2.1 v a (gen.proper v gv).1 ⟨ha.1,ha.2,av⟩ vy⟩

theoremₛ hit_least (right : Ropen_d C S C W)
    (contains : ∀ p, M.mem p U → ∀ x, M.mem x C → ent p x H → M.mem x W) :
    M.MemberSubset Y W := by
  have minimal : ∀ X, Ropen_d C S C X → M.mem c X → M.MemberSubset C X :=
    fun _ h cx a ha => h.2.1 c a hc ⟨ha,properC ha,high a ha⟩ cx
  apply ropen_countable_le_l zf dst enum onto hc (properC hc) hc minimal op right
    (fun _ h => (op.1 _ h).1)
  intro Ω gen _ hy
  obtain_dep ⟨p,pu,x,gx,px⟩ := (truth_of_occurrence Z dst hc high dom name nt hit gen).mp hy
  exact ⟨x,gx,contains p pu x (gen.proper x gx).1 px⟩

omit dom name nt hit op in
theoremₛ agreement_on_hits (reg : Regular_d M C S B O z)
    (hy : M.mem Y B)
    (dom : ∀ p x, ent p x H → M.mem p T)
    (name : Birth.RuleName_d M c T C H t) (nt : Name_d M C t)
    (hit : Bv_hit_d C S C c t U Y)
    (diag : Diagonal_d pairs D V C g J B O h)
    (forward : ∀ x, M.mem x C → ∃ y, M.mem y C ∧ Match_d M D V C g J x y)
    (backward : ∀ y, M.mem y C → ∃ x, Match_d M D V C g J x y)
    (same : ∀ x y, Match_d M D V C g J x y → ∀ p, ent p x H ↔ ent p y H) : ent Y Y h := by
  have op := (reg.1 Y).mp hy
  obtain_dep ⟨L,hl,yl⟩ := diag.1.1.1.2.2 Y hy
  obtain_dep ⟨W,hw,wy⟩ := diag.1.2 Y hy
  have sub : M.MemberSubset Y L := by
    apply hit_least Z enum onto dst hc high dom name nt hit op ((reg.1 L).mp hl)
    intro p pu x hx px
    obtain_dep ⟨y,hy,xy⟩ := forward x hx
    exact (((diag.2.2 Y L).mp yl).2.2 x y xy).mpr
      (hit_includes Z enum onto dst hc high dom name nt hit op pu hy ((same x y xy p).mp px))
  have rev : M.MemberSubset Y W := by
    apply hit_least Z enum onto dst hc high dom name nt hit op ((reg.1 W).mp hw)
    intro p pu y hy py
    obtain_dep ⟨x,xy⟩ := backward y hy
    exact (((diag.2.2 W Y).mp wy).2.2 x y xy).mp
      (hit_includes Z enum onto dst hc high dom name nt hit op pu xy.1 ((same x y xy p).mpr py))
  have le := ((reg.2.2 L Y).mp ((diag.2.1 Y W L Y yl wy).mp
    ((reg.2.2 Y W).mpr ⟨hy,hw,rev⟩))).2.2
  exact Z.1.eq_of_same_members L Y (fun x => ⟨le x,sub x⟩) ▸ yl

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
