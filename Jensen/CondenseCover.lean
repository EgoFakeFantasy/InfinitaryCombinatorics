import CondenseSuccessor

/-! # Unbounded hulls at a limit of levels

The birth level of a point outside an earlier carrier is at least
that carrier. Its marker belongs to the hull. Consequently every
finite family is seen inside one of the marked levels, where the
induction hypothesis applies. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

structure AtLimit (Z : M.Models ZF) (ω γ U L X : M.Domain) : Prop where
  hw : M.IsOmega ω
  layer : Layer_d (pairs Z) ω γ U L
  rows : LimitRows Z ω γ U L
  prior : PriorCollapse Z ω γ
  sub : M.MemberSubset X U
  closed : Floor_d (pairs Z) ω U X
  unbounded : ∀ {δ V N}, M.mem δ γ → Layer_d (pairs Z) ω δ V N → ¬ M.MemberSubset X V

namespace AtLimit
variable (h : AtLimit Z ω γ U L X)
include h

theoremₛ cover (fp : Finite_d (pairs Z) ω p) (pu : M.MemberSubset p U) :
    ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.mem V X ∧ M.MemberSubset p V := by
  obtain ⟨δ,V,N,d,v,pv⟩ := h.rows.compact h.hw fp pu
  have out : ∃ w, M.mem w X ∧ ¬ M.mem w V :=
    Classical.byContradiction fun no => h.unbounded d v fun w m =>
      Classical.byContradiction fun n => no ⟨w,m,n⟩
  obtain ⟨w,m,n⟩ := out
  obtain ⟨W,R,_,_,_,b⟩ := h.layer.birth h.hw (h.sub _ m)
    (fun a => n ((v.stage h.hw).2.2.1 _ a))
  obtain ⟨ξ,r⟩ := b.1.2
  refine ⟨ξ,W,R,r.strict h.layer h.hw b.1.1,r,(h.closed.decode h.hw m b).1,?_⟩
  rcases v.compare r h.hw with ⟨_,e,_⟩|⟨l,_⟩|⟨l,_⟩
  · exact e ▸ pv
  · exact sub_comp pv (v.grows r h.hw l).1
  exact (n (r.draw v h.hw l b.2.2.1)).elim

theoremₛ two (xu : M.mem x U) (yu : M.mem y U) :
    ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.mem V X ∧
      M.mem x V ∧ M.mem y V := by
  have k : Inputs_d U x y x y x y x := ⟨xu,yu,xu,yu,xu,yu,xu⟩
  obtain ⟨_,fp,pu,xp,yp,_⟩ := k.support Z h.hw
  obtain ⟨δ,V,N,d,v,m,b⟩ := h.cover fp pu
  exact ⟨δ,V,N,d,v,m,b _ xp,b _ yp⟩

theoremₛ local_map (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N)
    (cut : Slice_d X V Y) : ∃ η W R j, M.MemberSubset η δ ∧
      Layer_d (pairs Z) ω η W R ∧ Collapse_d (pairs Z) ω V N Y W R j :=
  h.prior d v Y cut.right (h.closed.slice h.hw v (v.grows h.layer h.hw d).1 cut)

theoremₛ ext : Mc_ext_d X := by
  intro x xx y yx m
  obtain ⟨_,V,_,d,v,_,xv,yv⟩ := h.two (h.sub _ xx) (h.sub _ yx)
  obtain ⟨Y,c⟩ := slice_ex Z X V
  obtain ⟨_,W,_,j,_,r,k⟩ := h.local_map d v c
  have g := k.1
  obtain ⟨a,aw,e⟩ := g.function.2.1 _ ((c _).mpr ⟨xx,xv⟩)
  obtain ⟨b,bw,f⟩ := g.function.2.1 _ ((c _).mpr ⟨yx,yv⟩)
  have eq : a = b := by
    apply mc_transitive_ext_l Z.1 (r.tr h.hw) a aw b bw
    intro z zw
    obtain ⟨w,t⟩ := g.onto z zw
    exact (g.member _ _ _ _ t e).symm.trans
      ((m w (c.left _ (g.function.bound_l t).1)).trans (g.member _ _ _ _ t f))
  exact g.injective _ _ _ e (eq.symm ▸ f)

end AtLimit

end InfinitaryCombinatorics.Jensen.Fine
