import MorassCutControl

/-! # A local test for an intermediate fixed seed

At a continuous comparison the visible instructions are cofinal.
A violation at an intermediate seed would already occur in the
predecessors of one visible instruction. Compress that cut and
test the very same seed on the lower carrier.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate VisibleControls_d / visibleControls_m (ω A κ β B W s p X) in M using I :=
  ⟪∀ e ∈ s, On_d(e,X) → ∀ v, Pred_d(W,s,e,v) →
    ∃ V ∈ X, ∃ m, Incl_d(m,X) ∧ Controls_d(ω,A,κ,β,B,v,p,V,m)⟫

set_predicate LowerFixed_d / lowerFixed_m (ω A κ β X j) in M using I :=
  ⟪∀ V ∈ X, ∀ η ∈ β, ∀ N D R F, Layer_d(ω,η,V,N) → Level_d(A,V,N,D,R,F) →
    κ ∈ V → ∀ m, Finite_d(ω,m) → Incl_d(m,V) → Incl_d(m,X) → Fix_d(D,F,κ,m,j)⟫

end

theoremₛ FirstSpan_d.reach (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ)
    (fp : Finite_d (pairs Z) ω p) (ik : M.mem i κ)
    (h : Hull_d U B s i p p X) (kx : M.mem κ X) (co : CofinalTrace_d β X) :
    Reach_d W s X s := by
  have src := (arc.good loc.1).toBasis.cut loc.2.2.2.1.1
  obtain ⟨r,hit⟩ := reach_ex Z W s X
  have seg := hit.seg src.ord
  have rs : r = s := by
    apply (earlier_or_eq Z seg).resolve_left
    intro old
    have pu := sub_comp h.2.1.2.1 h.1
    obtain ⟨Y,g⟩ := (src.cut seg.1).hull (sub_comp (sm.2.1.transitive _ sm.1) loc.2.1) pu pu
    have xy := (hit.hull Z src.ord h).seed_mono g ((sm.2.1.mem sm.1).transitive _ ik)
    obtain ⟨b,bb,cap⟩ := loc.bound arc sm wk old fp g (xy _ kx)
    obtain ⟨a,ab,ax,ba⟩ := co _ bb
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ ((sm.2.1.mem bb).transitive
      _ (cap _ ab (xy _ ax)) _ ba)
  exact rs ▸ hit

theoremₛ FirstSpan_d.continuous_seed (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β)
    (wk : M.mem ω κ) (kl : M.IsLimitOrdinal κ)
    (fp : Finite_d (pairs Z) ω p) (ik : M.mem i κ)
    (h : Hull_d U B s i p p X) (kx : M.mem κ X) (co : CofinalTrace_d β X)
    (vis : VisibleControls_d (pairs Z) ω A κ β B W s p X)
    (jk : M.mem j κ) (test : LowerFixed_d (pairs Z) ω A κ β X j) :
    Fix_d B s κ p j := by
  have src := (arc.good loc.1).toBasis.cut loc.2.2.2.1.1
  have reach := loc.reach arc sm wk fp ik h kx co
  have cut := loc.openCut arc sm.limit sm.1 wk kl
  have pu := sub_comp h.2.1.2.1 h.1
  have ku := sub_comp (sm.2.1.transitive _ sm.1) loc.2.1
  obtain ⟨Y,g⟩ := src.hull (sub_comp (kl.1.transitive _ jk) ku) pu pu
  apply g.fix_iff.mpr
  intro z zk zy
  obtainₛ q, one := ⟪{z}⟫
  have fq := (tiny_single Z arc.hw z).finite (fun x m => (one _).mp m)
  obtain ⟨v,H,old,k,qh⟩ := cut_capture src cut g fq (fun _ m => ((one _).mp m).symm ▸ zy)
  obtain ⟨e,es,on',u,pred,vu,_⟩ := common_predecessor Z src.ord reach cut old old
  obtain ⟨V,vx,m,mx,fm,mv,kv,η,eb,N,D,R,F,l,d,check⟩ := vis _ es on' _ pred
  have f := check j jk (test _ vx _ eb _ _ _ _ l d kv m fm mv mx)
  exact k.fix_iff.mp (f.shrink vu (sub_id _)) z zk (qh _ ((one z).mpr rfl))

end InfinitaryCombinatorics.Jensen.Morass
