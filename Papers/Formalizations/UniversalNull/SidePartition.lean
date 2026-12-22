import Formalizations.UniversalNull.MajoritySide

/-! A clopen partition can be read before or after forcing. A common
decision on its pieces is therefore a decision on the union. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "leB" => Below_d M B R B
variable {A' T' P' s' t' u' v' : (Ext).Domain}
   (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
   (vp : Qval_d M B R B Ω t P')
   (gb : Ω b) (hy : M.mem Y D)
local_alias "hit" => InFiber M Z B R Ω Y
local_alias "ez" => preserves_zfc_l ord Z gen
variable (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)

include Z hw py in
theoremₛ expand_parts {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (e : M.Domain → N₀.Domain)
    (ei : Function.Injective e) (full : ∀ q v, N₀.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {Q' : N₀.Domain} (power : N₀.IsPowerSetOf Q' (e w))
    (part : TwoParts_d M U I J) (ci : Clopen_d M w P I) (cj : Clopen_d M w P J) :
    ∃ U' I' J', RandomInput.Expand_d N₀ (e w) Q' (e U) U' ∧
      RandomInput.Expand_d N₀ (e w) Q' (e I) I' ∧ RandomInput.Expand_d N₀ (e w) Q' (e J) J' ∧
      Clopen_d N₀ (e w) Q' I' ∧ Clopen_d N₀ (e w) Q' J' ∧ TwoParts_d N₀ U' I' J' := by
  have law := checked_law Z Z' e ei full hw py
  have dense := (law.2 Q' power).1
  obtain_dep ⟨I',exI,cI,tI,_⟩ := (law.2 Q' power).2 (e I) (check_clopen e ei full ci)
  obtain_dep ⟨J',exJ,cJ,tJ,_⟩ := (law.2 Q' power).2 (e J) (check_clopen e ei full cj)
  obtainₛ U',un := ⟪I' ∪ J'⟫
  refine ⟨U',I',J',?_,exI,exJ,cI,cJ,un,?_⟩
  · apply expand_unique Z' law.1 dense (clopen_union Z' law.1 cI cJ un)
    intro x
    have cu := clopen_union Z hw ci cj part.1
    by_cases hx : N₀.mem x (e P)
    · obtain_dep ⟨a,ha,rfl⟩ := (full P x).mp hx
      rw [and_iff_right hx,un _,tI _ hx,tJ _ hx,image_member_l e ei full,
        image_member_l e ei full,image_member_l e ei full]
      exact part.1 a
    exact iff_of_false (fun h => hx ((subset_iff e ei full).mpr cu.1 _ h)) (fun h => hx h.1)
  intro x hI hJ
  obtain_dep ⟨u,ui,uj⟩ := common_old_point e ei full ci cj ((exI x).mp hI).2 ((exJ x).mp hJ).2
  exact part.2 u ui uj

include Z enum onto hw py ord top names step big reg hy in
theoremₛ side_partition (part : TwoParts_d M U I J) (ci : Clopen_d M w P I)
    (cj : Clopen_d M w P J) (hp : M.mem p B)
    (a : ForceSide_d M B R b w Y I p i) (d : ForceSide_d M B R b w Y J p i) :
    ForceSide_d M B R b w Y U p i := by
  apply side_of_values Z enum onto ord top step reg hy hp
  intro Ω gen gp gb e ch ei full
  have ez' := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have power := (read_full_random Z ord gen e hw py names ei full hp gp va vt vp).2.1.1
  have nat := (checked_law Z ez' e ei full hw py).1
  obtain_dep ⟨U',I',J',eu,ei',ej',cI,cJ,parts⟩ := expand_parts Z hw py ez' e ei full power part ci cj
  have left := side_value Z ord step reg gen hy e ch gp a
  have right := side_value Z ord step reg gen hy e ch gp d
  constructor
  · intro wi
    obtain_dep ⟨s,hs,ms⟩ := left.mp wi
    obtain_dep ⟨t,ht,mt⟩ := right.mp wi
    obtain_dep ⟨u,hu,un⟩ := fiber_union Z hw py ord names step big reg gen va vt vp gb hy e ei full hs ht
    refine ⟨u,hu,(majority_iff ez' power eu).mpr ?_⟩
    intro low
    rcases half_part ez' nat power parts cI cJ low with h|h
    · exact ms P' I' power ei' (half_subset ez' h (fun x hx _ => (un x).mpr (.inl hx)))
    exact mt P' J' power ej' (half_subset ez' h (fun x hx _ => (un x).mpr (.inr hx)))
  rintro ⟨s,hs,ms⟩
  apply Classical.byContradiction
  intro no
  apply ms P' U' power eu
  apply half_add ez' nat power parts
  · exact Classical.byContradiction fun h => no (left.mpr ⟨s,hs,(majority_iff ez' power ei').mpr h⟩)
  exact Classical.byContradiction fun h => no (right.mpr ⟨s,hs,(majority_iff ez' power ej').mpr h⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
