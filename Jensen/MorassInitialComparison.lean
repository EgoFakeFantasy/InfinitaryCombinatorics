import MorassTraceMonotone

/-! # Factor an initial segment at an arbitrary shared label

Unlike the endpoint factorization, the chosen value need not
be last in either chart. Only the comparison is truncated.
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

theoremₛ initial_factor (Z : M.Models ZF) (src : Arrow_d u θ F)
    (dst : Arrow_d v θ H) (uo : M.IsOrdinal u) (vo : M.IsOrdinal v)
    (e : Rd_entry_d a t F) (d : Rd_entry_d b t H) (cut : M.SuccessorOf s a)
    (prior : ∀ x z, M.mem x a → Rd_entry_d x z F → ∃ y, M.mem y b ∧ Rd_entry_d y z H) :
    ∃ f, Arrow_d s v f ∧ Product_d f H F ∧ Rd_entry_d a b f ∧
      ∀ g, Arrow_d s v g → Product_d g H F → f = g := by
  have hit (x) (xs : M.mem x s) : ∃ z, Coincide_d F H x z := by
    rcases pred_cases Z cut xs with rfl|xa
    · exact ⟨b,t,e,d⟩
    obtain ⟨l,m⟩ := src.get (uo.transitive _ (src.fn.bound_l e).1 _ xa)
    obtain ⟨y,_,n⟩ := prior _ _ xa m
    exact ⟨y,l,m,n⟩
  obtain ⟨f,arr,p,uniq⟩ := factor_on Z src dst vo hit
  obtain ⟨y,ay⟩ := arr.get cut.predecessor_mem
  obtain ⟨z,yz⟩ := dst.get (arr.fn.bound_l ay).2
  obtain rfl := src.eq (p _ _ _ ay yz) e
  exact ⟨f,arr,p,dst.inj Z vo yz d ▸ ay,uniq⟩

set_predicate InitialMaps_d / initialMaps_m (κ θ Q) in M :=
  ⟪∀ i j F H x y t s v, Incl_d(i,j) → rd_entry0_sat_l(i,F,Q) → rd_entry0_sat_l(j,H,Q) →
    rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(y,t,H) → Formula.satisfies_isSuccessor_iff(s,x) →
    v ∈ κ → Arrow_d(v,θ,H) →
    ∃ f, Arrow_d(s,v,f) ∧ Product_d(f,H,F) ∧ rd_entry0_sat_l(x,y,f) ∧
      ∀ g, Arrow_d(s,v,g) → Product_d(g,H,F) → Same_d(f,g)⟫

theoremₛ selected_initial (base : Base Z ω κ)
    (node : Node_d (pairs Z) ω U U L B W E)
    (pack : Rd_triple_d P T G A) (k : KPair_d M A J D)
    (table : InjectionTable_d (pairs Z) κ θ J) (rev : ReverseTable_d (pairs Z) κ θ D)
    (r : LabelSet_d θ κ U B E P R) (q : ChartSelection_d κ U B E P μ R Q) :
    InitialMaps_d κ θ Q := by
  intro i j F H x y t s v ij m n e d cut vk dst
  obtain ⟨_,_,_,u,a⟩ := (r _ _).mp ((q _ _).mp m).1
  exact initial_factor Z a.arrow.2 dst (base.ord.mem a.arrow.1) (base.ord.mem vk)
    e d cut (fun _ _ => selected_monotone base node pack k table rev r q ij m n e d)

end InfinitaryCombinatorics.Jensen.Morass
