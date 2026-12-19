import MorassFirstInjection
import MorassGraphCollapse

/-! # Canonical injections commute with chart collapse

A collapsed injection is still total by the reverse table. A smaller
competitor in the image would lift to a candidate with a failure witness
in the same hull. Initiality of the layer orders then allows comparison
even when the collapsed carriers differ.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Canonical_d / canonicalInjection_m (ω κ β f) in M using I :=
  ⟪∃ δ T R, Layer_d(ω,δ,T,R) ∧ FirstInjection_d(κ,β,T,R,f)⟫

theoremₛ FirstInjection_d.grows (f₀ : FirstInjection_d (pairs Z) κ β T R f)
    (g : Grows_d T R U L) (o : Order L U) : FirstInjection_d (pairs Z) κ β U L f := by
  refine ⟨g.1 _ f₀.1,f₀.2.1,?_⟩
  intro r ru rf
  have rt := g.down o ru f₀.1 rf
  exact f₀.2.2 _ rt ((g.test rt f₀.1).mp rf)

theoremₛ FirstInjection_d.unique (h : FirstInjection_d (pairs Z) κ β T R f)
    (k : FirstInjection_d (pairs Z) κ β T R g) (o : Order R T) : f = g := by
  rcases o.cmp h.1 k.1 with e|e|e
  · exact e
  · exact (k.2.2 _ h.1 e h.2.1).elim
  exact (h.2.2 _ k.1 e k.2.1).elim

theoremₛ Canonical_d.unique (a : Canonical_d (pairs Z) ω κ β f)
    (b : Canonical_d (pairs Z) ω κ β g) (hw : M.IsOmega ω) : f = g := by
  obtain ⟨δ,T,R,l,h⟩ := a
  obtain ⟨γ,U,L,r,k⟩ := b
  rcases l.compare r hw with ⟨_,rfl,rfl⟩|⟨d,_⟩|⟨d,_⟩
  · exact h.unique k (l.well hw)
  · exact (h.grows (l.grows r hw d) (r.well hw)).unique k (r.well hw)
  exact h.unique (k.grows (r.grows l hw d) (l.well hw)) (l.well hw)

theoremₛ injection_values (rev : ReverseTable_d (pairs Z) κ θ D)
    (a : Access Z U L X 8) (dx : M.mem D X) (bt : M.mem β θ)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo (pairs Z) f β κ)
    (ax : M.mem x X) (e : Rd_entry_d x y f) : M.mem y X := by
  obtain ⟨⟨_,d⟩,flip⟩ := rev β bt f inj
  obtain ⟨g,gx,r⟩ := a.right (by decide) dx fx d
  obtain ⟨w,wx,h⟩ := a.right (by decide) gx ax ((flip _ r _ _).mp e)
  exact Transitions.value_unique (fn0_of_function_l (ZF.modelsKP Z) inj.1)
    ((flip _ r _ _).mpr h) e ▸ wx

theoremₛ injection_image (rev : ReverseTable_d (pairs Z) κ θ D)
    (a : Access Z U L X 8) (c : Chart Z ω U L X V N j)
    (dx : M.mem D X) (bt : M.mem β θ) (inj : M.IsSetInjectionFromTo (pairs Z) f β κ)
    (fg : Rd_entry_d f g j) (bx : Rd_entry_d β x j) (ki : Rd_entry_d κ i j) :
    M.IsSetInjectionFromTo (pairs Z) g x i := by
  have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
  have pull {u v} (e : Rd_entry_d u v g) :
      ∃ s t, Rd_entry_d s u j ∧ Rd_entry_d t v j ∧ Rd_entry_d s t f := by
    obtain ⟨p,k,m⟩ := e
    obtain ⟨s,su⟩ := c.back (k.mem_l M c.vt (c.vt _ (c.tar fg) _ m)).1
    obtain ⟨t,tv⟩ := c.back (k.mem_l M c.vt (c.vt _ (c.tar fg) _ m)).2
    exact ⟨_,_,su,tv,(c.entry a (by decide) fg su tv).mpr ⟨p,k,m⟩⟩
  have gh : Fn0_d x i g := by
    refine ⟨?_,?_,?_⟩
    · intro p m
      obtain ⟨q,n,w⟩ := c.pre fg m
      obtain ⟨s,sb,t,tk,k⟩ := fn.1 _ n
      obtain ⟨sx,tx⟩ := a.kpair (by decide) (c.src w) k
      obtain ⟨u,su⟩ := c.map sx
      obtain ⟨v,tv⟩ := c.map tx
      exact ⟨u,(c.mem su bx).mp sb,v,(c.mem tv ki).mp tk,(c.kpair a (by decide) w su tv).mp k⟩
    · intro u ux
      obtain ⟨s,sb,su⟩ := c.pre bx ux
      obtain ⟨t,tk,e⟩ := fn.2.1 s sb
      obtain ⟨v,tv⟩ := c.map (injection_values rev a dx bt (c.src fg) inj (c.src su) e)
      exact ⟨v,(c.mem tv ki).mp tk,(c.entry a (by decide) fg su tv).mp e⟩
    intro u _ v _ w _ e d
    obtain ⟨s,t,su,tv,m⟩ := pull e
    obtain ⟨r,y,ru,yw,n⟩ := pull d
    obtain rfl := (c.eq su ru).mpr rfl
    exact (c.eq tv yw).mp (Transitions.value_unique fn m n)
  refine ⟨fn0_function_l (ZF.modelsKP Z) gh,?_⟩
  intro u v w e d
  obtain ⟨s,t,su,tw,m⟩ := pull e
  obtain ⟨r,y,rv,yw,n⟩ := pull d
  obtain rfl := (c.eq tw yw).mpr rfl
  exact (c.eq su rv).mp (inj.2 _ _ _ m n)

theoremₛ Catalog_d.collapse (cat : Catalog_d (pairs Z) κ θ T R C)
    (rev : ReverseTable_d (pairs Z) κ θ D)
    (a : Access Z U L X 8) (c : Chart Z ω U L X V N j)
    (gr : Grows_d T R U L) (l : Layer_d (pairs Z) ω η V N)
    (cx : M.mem C X) (dx : M.mem D X)
    (bt : M.mem β θ) (bx : Rd_entry_d β x j) (ki : Rd_entry_d κ i j) :
    ∃ f g, FirstInjection_d (pairs Z) κ β T R f ∧ Rd_entry_d f g j ∧
      Canonical_d (pairs Z) ω i x g := by
  obtain ⟨⟨_,e⟩,cert⟩ := cat β bt
  obtain ⟨h,hx,d⟩ := a.right (by decide) cx (c.src bx) e
  obtain ⟨f,W,k,first,test⟩ := cert _ d
  obtain ⟨fx,wx⟩ := a.kpair (by decide) hx k
  obtain ⟨g,fg⟩ := c.map fx
  refine ⟨f,g,first,fg,η,V,N,l,c.tar fg,
    injection_image rev a c dx bt first.2.1 fg bx ki,?_⟩
  intro s sv sg
  obtain ⟨r,rs⟩ := c.back sv
  have rf := (c.rel _ _ _ _ rs fg).mpr sg
  have rt := gr.down c.well (c.sub _ (c.src rs)) first.1 rf
  obtain ⟨⟨_,m⟩,bad⟩ := test r rt ((gr.test rt first.1).mp rf)
  obtain ⟨p,px,n⟩ := a.right (by decide) wx (c.src rs) m
  exact (bad p n).excludes a c px rs bx ki

end InfinitaryCombinatorics.Jensen.Morass
