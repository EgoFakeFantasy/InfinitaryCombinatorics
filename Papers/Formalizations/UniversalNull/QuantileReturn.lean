import Formalizations.UniversalNull.LawZero
import Formalizations.UniversalNull.QuantilePush

/-! The composition preserves the source law. For any one initial cut, the membership disagreement has probability zero. -/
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
variable (ph : Push_d pairs w P P f μ ν) (pg : Push_d pairs w P P g ν μ)
    (of' : Ordered_d M C f) (og : Ordered_d M C g)

include hw ma mb ph pg of' og in
theoremₛ return_map :
    ∃ h, Push_d pairs w P P h μ μ ∧ Ordered_d M C h ∧
      ∀ x y z, ent x y f → ent y z g → ent x z h := by
  obtainₛ h,fh,read := ⟪g ∘ f⟫ via ph.1, pg.1
  refine ⟨h,⟨fh,?_⟩,?_,fun x y z xy yz =>
    (read _ _).mpr ⟨ph.1.input_mem_of_pairMember xy,y,xy,yz⟩⟩
  · intro X bx
    obtain ⟨Y,s,r,a,ys,xr,sr⟩ := pg.2 _ bx
    obtain ⟨U,t,j,b,ut,yj,tj⟩ := ph.2 _ (borel Z mb ys)
    have e := unique Z mb yj ys
    subst j
    have hr := price Z ma xr
    have hs := price Z mb ys
    have ht := price Z ma ut
    refine ⟨U,t,r,?_,ut,xr,transitive Z hw ht hs hr tj.1 sr.1,transitive Z hw hr hs ht sr.2 tj.2⟩
    intro x
    constructor
    · intro xu
      obtain ⟨xp,y,yy,xy⟩ := (b _).mp xu
      obtain ⟨_,z,zx,yz⟩ := (a _).mp yy
      exact ⟨xp,z,zx,(read _ _).mpr ⟨xp,y,xy,yz⟩⟩
    rintro ⟨xp,z,zx,xz⟩
    obtain ⟨_,y,xy,yz⟩ := (read _ _).mp xz
    exact (b _).mpr ⟨xp,y,(lookup Z pg.1 a yz).mpr zx,xy⟩
  intro x y u v xu yv le
  obtain ⟨_,i,xi,iu⟩ := (read _ _).mp xu
  obtain ⟨_,j,yj,jv⟩ := (read _ _).mp yv
  exact og _ _ _ _ iu jv (of' _ _ _ _ xi yj le)

variable (M : Structure.{u}) in
set_predicate Failure_d / failure_m (P h K U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ P ∧ ∃ y, entry_sat_l(x,y,h) ∧ ¬ (x ∈ K ↔ y ∈ K)⟫

include hw ma in
theoremₛ one_side (xr : ent X r μ) (ys : ent Y s μ)
    (cmp : M.MemberSubset X Y ∨ M.MemberSubset Y X) (le : ValueLE_d M s r)
    (diff : Minus_d M Y X T) : Negligible_d M μ T := by
  rcases cmp with h|h
  · obtain ⟨t,tt⟩ := ma.1 _ (borel_minus Z hw (borel Z ma ys) (borel Z ma xr) diff)
    exact ⟨t,tt,equal_nested Z hw ma xr ys h le diff tt⟩
  exact small_empty Z ma fun x xt => ((diff x).mp xt).2 (h x ((diff x).mp xt).1)

variable (ret : Push_d pairs w P P h μ μ) (ord : Ordered_d M C h)
include hw ma cc ret ord in
theoremₛ failure_zero (kc : M.mem K C) (fail : Failure_d M P h K U) : Negligible_d M μ U := by
  obtain ⟨Y,s,r,pre,ys,kr,sr⟩ := ret.2 K (borel_open Z (open_of_clopen ((cc _).mp kc).1))
  have cmp := compare_pre Z hw cc ret.1 ord kc pre
  obtainₛ A,a := ⟪x ∈ Y | x ∉ K⟫
  obtainₛ B,b := ⟪x ∈ K | x ∉ Y⟫
  apply small_pair Z hw ma (one_side Z hw ma kr ys cmp sr.1 a) (one_side Z hw ma ys kr cmp.symm sr.2 b)
  intro x
  rw [fail x,a x,b x]
  constructor
  · rintro ⟨_,y,xy,miss⟩
    rw [lookup Z ret.1 pre xy]
    by_cases e : M.mem x K
    · exact .inr ⟨e,fun h => miss ⟨fun _ => h,fun _ => e⟩⟩
    exact .inl ⟨Classical.byContradiction fun n => miss
      ⟨fun g => (e g).elim,fun g => (n g).elim⟩,e⟩
  intro d
  have xp := d.elim (fun a => ((pre _).mp a.1).1) (fun b => ((cc _).mp kc).1.1 x b.1)
  obtain ⟨y,_,xy⟩ := ret.1.2.2 x xp
  rw [lookup Z ret.1 pre xy] at d
  exact ⟨xp,y,xy,fun e => d.elim (fun g => g.2 (e.mpr g.1)) (fun g => g.2 (e.mp g.1))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
