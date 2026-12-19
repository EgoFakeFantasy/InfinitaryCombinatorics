import SquareHeight

/-! # The exact same square graph in two models

The range power sets can differ. Work with the rank characterization
when going up, then check that restricting to proper limit indices
changes no pair at all. In particular the original graph is retained. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {ω κ θ δ S F : M.Domain}

theoremₛ relation_subset (Z : M.Models ZF) {A B} (r : M.IsSetRelation (pairs Z) A)
    (h : ∀ a b, Rd_entry_d a b A → Rd_entry_d a b B) : M.MemberSubset A B := by
  intro p m
  obtain ⟨a,b,k⟩ := r _ m
  obtain ⟨q,t,n⟩ := h a b ⟨p,k,m⟩
  exact (kpair_unique_l M Z.1 t k) ▸ n

theoremₛ transfer_graph (Z : M.Models ZF) (W : N.Models ZF) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ko : M.IsOrdinal κ) (ho : M.IsOrdinal θ)
    (lim : Limits θ S) (sq : ShortSystem κ θ S F) :
    ∃ T, Limits (e θ) T ∧ ShortSystem (e κ) (e θ) T (e F) := by
  let K := ZF.modelsKP Z
  let L := ZF.modelsKP W
  have r := to_ranked Z ko ho lim sq
  have t := (KP.kp_ord_image_l K L e inj full).mp ho
  have up := oc_card_square_transfer_l K L e inj full r
  obtain ⟨T,l⟩ := limits W (e θ) t
  obtain ⟨G,g,cut⟩ := from_ranked W t up l
  have dom {a b} (ab : Rd_entry_d a b (e F)) : N.mem a T := by
    obtain ⟨x,y,rfl,rfl,xy⟩ := KP.kp_edge_reflect_l K L e inj full r.1.1 ab
    obtain ⟨_,_,fn,_⟩ := sq
    have m := (lim x).mp (fn.bound_l xy).1
    have xt := (KP.kp_mem_image_l e inj full).mpr m.1
    exact (l _).mpr ((limit_iff t xt).mpr
      ((KP.kp_limit_image_l K L e inj full).mp ((limit_iff ho m.1).mp m)))
  have eq : G = e F := by
    have gsub := relation_subset W (to_ranked W
      ((KP.kp_ord_image_l K L e inj full).mp ko) t l g).1.1
      (B := e F) fun a b ab => ((cut a b).mp ab).2
    have fsub := relation_subset W up.1.1 (B := G) fun a b ab => (cut a b).mpr ⟨dom ab,ab⟩
    exact W.1.eq_of_same_members _ _ fun a => ⟨gsub a,fsub a⟩
  exact ⟨T,l,eq ▸ g⟩

theoremₛ constructible_graph (Z : M.Models ZF) (ko : M.IsOrdinal κ) :
    ∃ δ, M.mem κ δ ∧ InnerNext_d (ZF.modelsKP Z) κ δ ∧ InnerSystem_d κ δ := by
  let A := ZF.models_kpi_l Z
  let L := innerModel Z
  let W := l_model_zf_l Z
  let k : L.Domain := ⟨κ,l_ordinal_l A ko⟩
  have ki := (l_ordinal_iff_l A k).mpr ko
  obtain ⟨d,t⟩ := ZF.exists_hartogsNumber W (pairs W) k
  obtain ⟨S,l,F,g⟩ := at_ordinal (l_model_zfl_l Z) ki t
  obtain ⟨T,m,u⟩ := transfer_graph W Z Subtype.val (fun _ _ p => Subtype.ext p)
    (full_inner Z) ki t.1 l g
  have kd := (t.2 k ki).mpr (ZF.exists_inclusionInjection W (pairs W) (fun _ h => h))
  exact ⟨d.val,kd,(innerNext_iff Z k d).mpr t,T,m,F.val,F.property,u⟩

end InfinitaryCombinatorics.Jensen.Square
