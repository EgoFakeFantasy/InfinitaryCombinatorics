import MorassCofinalRow

/-! # Which point should be split for a last node?

For a comparison ending at a new maximal node y, choose the image of
its endpoint before the split. Everything strictly below that endpoint
must already be read correctly. The split will move only the endpoint
and its upper tail.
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

set_predicate CutLift_d / cutLift_m (D S F h i k g x y a d) in M :=
  ⟪∃ f, Map_d(D,k,h,f) ∧ rd_entry0_sat_l(a,d,f) ∧ ReadsBelow_d(S,F,i,k,g,x,f) ∧
    GapsBelow_d(F,y,a,f)⟫

set_predicate ReadyCut_d / readyCut_m (G D S h F y d) in M :=
  ⟪∀ i ∈ h, ∀ g x k a, Recorded_d(G,i,h,g) → rd_entry0_sat_l(x,y,g) →
    Located_d(S,i,x,k,a) → CutLift_d(D,S,F,h,i,k,g,x,y,a,d)⟫

set_predicate AddsMark_d / addsMark_m (F y v H) in M :=
  ⟪∀ x b, rd_entry0_sat_l(x,b,H) ↔
    (rd_entry0_sat_l(x,b,F) ∨ (Same_d(x,y) ∧ Same_d(b,v)))⟫

theoremₛ add_mark (Z : M.Models ZF) (ord : M.IsOrdinal w) (vw : M.mem v w)
    (r : Arrow_d y u F) (o : M.IsOrdinal y) (uv : M.mem u v)
    (s : M.SuccessorOf z y) :
    ∃ H, Arrow_d z w H ∧ AddsMark_d F y v H := by
  let I := pairs Z
  obtain ⟨p,py⟩ := I.total y v
  obtainₛ H,read := ⟪F ∪ {p}⟫
  have d : AddsMark_d F y v H := by
    intro x b
    constructor
    · rintro ⟨t,m,e⟩
      rcases (read _).mp e with a|eq
      · exact .inl ⟨t,m,a⟩
      subst t
      exact .inr (kpair_injective_l M m py)
    rintro (⟨t,m,e⟩|⟨rfl,rfl⟩)
    · exact ⟨t,m,(read _).mpr (.inl e)⟩
    exact ⟨p,py,(read _).mpr (.inr rfl)⟩
  have low {x b} (a : Rd_entry_d x b F) : M.mem b v :=
    (ord.mem vw).transitive _ uv _ (r.fn.bound_l a).2
  have dom {x b} (a : Rd_entry_d x b F) : M.mem x y := (r.fn.bound_l a).1
  have fn : Fn0_d z w H := by
    constructor
    · intro t th
      rcases (read _).mp th with tf|rfl
      · obtain ⟨x,xy,b,bu,e⟩ := r.fn.1 _ tf
        exact ⟨x,(s _).mpr (.inl xy),b,ord.transitive _ vw _ ((ord.mem vw).transitive _ uv _ bu),e⟩
      exact ⟨y,s.predecessor_mem,v,vw,py⟩
    constructor
    · intro x xz
      rcases pred_cases Z s xz with rfl|xy
      · exact ⟨v,vw,(d _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
      obtain ⟨b,a⟩ := r.get xy
      exact ⟨b,ord.transitive _ vw _ (low a),(d _ _).mpr (.inl a)⟩
    intro x _ a _ b _ e m
    rcases (d _ _).mp e with e|⟨xy,av⟩ <;> rcases (d _ _).mp m with m|⟨xy',bv⟩
    · exact r.eq e m
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (xy' ▸ dom e)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (xy ▸ dom m)).elim
    exact Eq.trans av (Eq.symm bv)
  refine ⟨H,⟨fn,?_⟩,d⟩
  intro a b x t e m
  rcases (d _ _).mp e with e|⟨rfl,rfl⟩ <;> rcases (d _ _).mp m with m|⟨rfl,rfl⟩
  · exact r.strict e m
  · exact iff_of_true (dom e) (low e)
  · exact iff_of_false
      (fun l => KP.mem_irrefl_d (ZF.modelsKP Z) _ (o.transitive _ (dom m) _ l))
      (fun l => KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ord.mem vw).transitive _ (low m) _ l))
  exact iff_of_false (KP.mem_irrefl_d (ZF.modelsKP Z) _) (KP.mem_irrefl_d (ZF.modelsKP Z) _)

end InfinitaryCombinatorics.Jensen.Morass
