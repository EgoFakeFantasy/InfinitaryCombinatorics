import MorassTwoSingleBounds
import MorassTwoSinglePoint

/-! # Completion of a single moving coordinate below a regular cardinal

Use the common transport construction on the given projection.
One label and cofinally many resets suffice. The terminal ancestor
path restricts to the prescribed graph on every selected stage.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate MotionEnd_d / morassTwoMotionEnd_m (F H N J P K θ p) in M :=
  ⟪(∃ B, Cell_d(F,H,θ,B)) ∧ N ∈ θ ∧ OneJumpValue_d(K,N) ∧ Ancestors_d(F,H,N,p) ∧
    (∀ i x, rd_entry0_sat_l(i,x,P) → rd_entry0_sat_l(i,x,p)) ∧
    ∀ i ∈ J, ∀ f x, rd_entry0_sat_l(i,f,K) → rd_entry0_sat_l(i,x,P) → SingleGap_d(f,x,N)⟫

theoremₛ SingleMotion_d.finish (h : SingleMotion_d V H N J P)
    (tab : MotionTable_d V H P R) (out : CompletedTransport Z V H J R F L K)
    (n : M.IsOrdinal N) : ∃ θ p, MotionEnd_d F H N J P K θ p := by
  have st := out.front
  have hl := out.tj
  obtain ⟨_,uh⟩ := out.lim.2.1
  obtain ⟨i,a,_⟩ := out.cofinal _ uh
  obtain ⟨_,ix⟩ := h.1.1.get a
  obtain ⟨_,r⟩ := out.arrows.1 _ a
  have pt := (st.bounds hl (out.last r) (h.terminal tab out n r ix).2.1).2
  obtain ⟨p,anc⟩ := Ancestors_d.make st hl pt
  obtain ⟨θ,B,c,l⟩ := pt
  refine ⟨θ,p,⟨B,c⟩,l,?_,anc,?_,fun _ _ _ _ => h.terminal tab out n⟩
  · intro j f d t y ty gap
    obtain ⟨_,jz⟩ := h.1.1.get (out.marked d)
    have step := h.terminal tab out n d jz
    obtain rfl := step.2.2 _ gap
    exact st.value hl (out.last d) ty step.2.1
  intro j z jz
  obtain ⟨_,d⟩ := out.arrows.1 _ (h.1.1.fn.bound_l jz).1
  exact anc.hit st hl ⟨_,out.last d,(h.terminal tab out n d jz).2.1⟩

theoremₛ SingleMotion_d.complete (h : SingleMotion_d V H N J P)
    (st : Limit Z V H) (base : Base Z ω κ) (hk : M.mem H κ)
    (n : M.IsOrdinal N) (width : NarrowLevels_d V H κ)
    (resets : ResetsAt_d V H) (suc : M.SuccessorOf L H) :
    ∃ R F K θ p, MotionTable_d V H P R ∧ MarkedEnd_d κ V H J R L F K ∧
      M.mem θ κ ∧ MotionEnd_d F H N J P K θ p := by
  obtain ⟨R,tab⟩ := motion_table st.toStage P
  have ctx := h.transport st tab
  obtain ⟨G,g⟩ := h.guide st tab
  obtain ⟨F,K,e⟩ := (ctx.marked_iff base hk width (h.bounds st tab resets) suc).mp ⟨H,G,g⟩
  obtain ⟨θ,p,m⟩ := h.finish tab (e.1.completed ctx) n
  obtain ⟨_,c⟩ := m.1
  exact ⟨R,F,K,θ,p,tab,e,e.1.1.2.2.2 _ suc.predecessor_mem _ _ c,m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
