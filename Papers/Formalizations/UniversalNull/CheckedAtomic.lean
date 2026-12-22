import Formalizations.UniversalNull.CheckedOpen
import YesMetaZFC.Model.Forcing.Ground.NameComparison

/-! Reflect equality forcing without external well-foundedness. On a common name support the bounded equality table is absolute, and an internal entry-minimal counterexample proves uniqueness. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full

include Z in
theoremₛ internal_table_equality (supp : Supp_d M B S) (tab : Fb_eq_table_d M B R B S F)
    (hs : M.mem s S) (ht : M.mem t S) (hp : M.mem p B) :
    Fb_rel_d M F p s t ↔ Eq_force_d M B R B p s t := by
  classical
  obtainₛ U,bad := ⟪x ∈ S | ∃ y ∈ S, ∃ q ∈ B,
    ¬ (fb_rel_sat_l(F,q,x,y) ↔ eq_force_sat_l(B,R,B,q,x,y))⟫
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨x,xu,minimal⟩ := entry_min_l zf ⟨s,(bad _).mpr ⟨hs,t,ht,p,hp,no⟩⟩
  obtain_dep ⟨hx,y,hy,q,hq,fail⟩ := (bad _).mp xu
  have ih {a b d r} (ab : ent a b x) (hd : M.mem d S) (hr : M.mem r B) :
      Fb_rel_d M F r a d ↔ Eq_force_d M B R B r a d := by
    apply Classical.byContradiction
    intro wrong
    exact minimal a b ab ((bad a).mpr ⟨(supp_entry_l M supp hx ab).1,d,hd,r,hr,wrong⟩)
  apply fail
  refine (tab q hq x hx y hy).trans (Iff.trans ?_
    (eq_force_unfold_l M zf ⟨S,hx,supp⟩ ⟨S,hy,supp⟩).symm)
  refine ⟨fun ⟨h,k⟩ => ⟨hq,?_,?_⟩,fun ⟨_,h,k⟩ => ⟨?_,?_⟩⟩
  · intro a b ab p bp pb
    obtain ⟨ha,hb⟩ := supp_entry_l M supp hx ab
    obtain_dep ⟨r,hr,d,hd,c,_,rz,rp,dc,rc,ad⟩ := h a ha b hb ab p bp.1 bp.2.1 bp.2.2 pb
    exact_pack ⟨r,d,c,⟨hr,rz,rp⟩,dc,rc,(ih ab hd hr).mp ad⟩
  · intro a b ab p bp pb
    obtain ⟨ha,hb⟩ := supp_entry_l M supp hy ab
    obtain_dep ⟨r,hr,d,_,c,_,rz,rp,dc,rc,da⟩ := k a ha b hb ab p bp.1 bp.2.1 bp.2.2 pb
    exact_pack ⟨r,d,c,⟨hr,rz,rp⟩,dc,rc,(ih dc ha hr).mp da⟩
  · intro a _ b _ ab p hp nz pq pb
    obtain_dep ⟨r,d,c,hr,dc,rc,ad⟩ := h a b ab p ⟨hp,nz,pq⟩ pb
    obtain ⟨ds,cb⟩ := supp_entry_l M supp hy dc
    exact_pack ⟨r,hr.1,d,ds,c,cb,hr.2.1,hr.2.2,dc,rc,(ih ab ds hr.1).mpr ad⟩
  · intro a ha b _ ab p hp nz pq pb
    obtain_dep ⟨r,d,c,hr,dc,rc,da⟩ := k a b ab p ⟨hp,nz,pq⟩ pb
    obtain ⟨ds,cb⟩ := supp_entry_l M supp hx dc
    exact_pack ⟨r,hr.1,d,ds,c,cb,hr.2.1,hr.2.2,dc,rc,(ih dc ha hr.1).mpr da⟩

include Z Z' inj full
theoremₛ checked_name (ns : Name_d M B s) : Name_d N₁ (ι B) (ι s) := by
  obtain_dep ⟨S,hs,supp⟩ := ns
  exact ⟨ι S,(im).mpr hs,(image_supp_l kp Z'.1 ι inj full).mp supp⟩

theoremₛ checked_equality (ns : Name_d M B s) (nt : Name_d M B t) (hp : M.mem p B) :
    Eq_force_d M B R B p s t ↔ Eq_force_d N₁ (ι B) (ι R) (ι B) (ι p) (ι s) (ι t) := by
  obtain_dep ⟨S,hs,ht,supp⟩ := name_support_l M (KP.exists_pair kp) (KP.exists_union kp) ns nt
  obtain_dep ⟨F,tab⟩ := fb_eq_table_exists_l M kp (ZF.separates_l zf) (R := R) (z := B) supp
  have tab' : Fb_eq_table_d N₁ (ι B) (ι R) (ι B) (ι S) (ι F) := by
    let ρ : Env M 4 := ⟨fun i => [B,R,S,F].get i,fun _ => B⟩
    exact ((fb_eq_table_sat_l M Z.1 ρ (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l ι inj full (fb_eq_table_delta_l ..) ρ).trans
        (fb_eq_table_sat_l N₁ Z'.1 _ _ _ _ _ _))).mp tab
  have rel : Fb_rel_d M F p s t ↔ Fb_rel_d N₁ (ι F) (ι p) (ι s) (ι t) := by
    let ρ : Env M 4 := ⟨fun i => [F,p,s,t].get i,fun _ => B⟩
    exact (fb_rel_sat_l M Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l ι inj full (fb_rel_delta_l ..) ρ).trans (fb_rel_sat_l N₁ Z'.1 _ _ _ _ _))
  exact (internal_table_equality Z supp tab hs ht hp).symm.trans (rel.trans
    (internal_table_equality Z' ((image_supp_l kp Z'.1 ι inj full).mp supp) tab'
      ((im).mpr hs) ((im).mpr ht) ((im).mpr hp)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
