import MorassWideCarrier

/-! # Keeping the entire lower diagram when the endpoint changes

Agreement is only needed on ordinals in the new trace and the
layers they index. No agreement above it is assumed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Branches_d.agreement (h : Branches_d (pairs Z) ω A κ β X i)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (du : M.MemberSubset δ U) (db : M.MemberSubset δ β)
    (sm : SmallLimit_d (pairs Z) ω κ δ)
    (trace : ∀ x, M.mem x δ ∧ M.mem x Q ↔ M.mem x β ∧ M.mem x X)
    (agree : ∀ η, M.mem η δ → ∀ V N, Layer_d (pairs Z) ω η V N →
      (M.mem V X ↔ M.mem V Q) ∧ ∀ z, M.mem z V → (M.mem z X ↔ M.mem z Q)) :
    Branches_d (pairs Z) ω A κ δ Q i := by
  have same (z) (m : M.mem z δ) : M.mem z X ↔ M.mem z Q :=
    ⟨fun a => ((trace _).mpr ⟨db _ m,a⟩).2,fun a => ((trace _).mp ⟨m,a⟩).2⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z zd zq
    obtain ⟨η,hb,hx,r⟩ := h.1.1 z (db _ zd) ((same _ zd).mpr zq)
    obtain ⟨hd,hq⟩ := (trace _).mpr ⟨hb,hx⟩
    exact ⟨η,hd,hq,r⟩
  · intro α ad aq ka
    exact (h.1.2 _ (db _ ad) ((same _ ad).mpr aq) ka).localize
      (fun z za => same z (sm.2.1.transitive _ ad _ za))
  · intro η hd hq kh V N D R F v b
    obtain ⟨top,sub⟩ := agree _ hd _ _ v
    exact (h.2.1 _ (db _ hd) ((same _ hd).mpr hq) kh _ _ _ _ _ v b).localize arc b sub top.mp
  intro α ad aq d
  obtain ⟨V,N,D,R,F,t,p,Y,g,u,vx,cut,f⟩ := h.2.2 _ (db _ ad) ((same _ ad).mpr aq) d
  obtain ⟨η,hd,v⟩ := g.below arc sm l du d.1 ad
  obtain ⟨top,sub⟩ := agree _ hd _ _ v
  have r : Slice_d Q V Y := fun z => (cut z).trans
    ⟨fun m => ⟨(sub _ m.2).mp m.1,m.2⟩,fun m => ⟨(sub _ m.2).mpr m.1,m.2⟩⟩
  exact ⟨_,_,_,_,_,_,_,_,g,u,top.mp vx,r,f⟩

theoremₛ fixed_carrier (Z : M.Models ZF) (iso : Mc_iso_d Y P j) (tp : M.TransitiveSet P)
    (vy : M.mem V Y) (tv : M.TransitiveSet V) (sub : M.MemberSubset V Y) :
    Rd_entry_d V V j ∧ FixedBy_d j V := by
  have fix := fixes_transitive Z iso tp tv sub
  obtain ⟨Q,qp,e⟩ := iso.function.2.1 _ vy
  have eq : V = Q := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · exact fun m => (iso.member _ _ _ _ (fix _ m) e).mp m
    intro zq
    obtain ⟨x,f⟩ := iso.onto _ (tp _ qp _ zq)
    have xv := (iso.member _ _ _ _ f e).mpr zq
    exact Transitions.value_unique iso.function (fix _ xv) f ▸ xv
  subst Q
  exact ⟨e,fix⟩

end InfinitaryCombinatorics.Jensen.Morass
