import MorassInjectionImage
import MorassInitialComparison

/-! # Reading every prefix from the same injection table

For a point t visible at i, the earlier labels present in the chart are
exactly those whose canonical t-code is below i. The value of that code
is unchanged when read in the chart at the collapsed position of t.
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
set_predicate TraceRead_d / traceRead_m (ω κ i F) in M using I :=
  ⟪∀ x t, rd_entry0_sat_l(x,t,F) →
    ∃ f g, Canonical_d(ω,κ,t,f) ∧ Canonical_d(ω,i,x,g) ∧
      ∀ b ∈ t, ∀ y, rd_entry0_sat_l(b,y,f) →
        (y ∈ i ↔ ∃ a, rd_entry0_sat_l(a,b,F)) ∧
        ∀ a, rd_entry0_sat_l(a,b,F) → rd_entry0_sat_l(a,y,g)⟫

theoremₛ Canonical_d.inj (h : Canonical_d (pairs Z) ω κ β f) :
    M.IsSetInjectionFromTo (pairs Z) f β κ := by
  obtain ⟨_,_,_,_,r⟩ := h
  exact r.2.1

theoremₛ Catalog_d.read (cat : Catalog_d (pairs Z) κ θ T R C)
    (rev : ReverseTable_d (pairs Z) κ θ D)
    (l : Layer_d (pairs Z) ω δ T R) (gr : Grows_d T R U L)
    (a : Access Z U L X 8) (c : Chart Z ω U L X V N j)
    (v : Layer_d (pairs Z) ω η V N) (cx : M.mem C X) (dx : M.mem D X)
    (ki : Rd_entry_d κ i j) (fix : FixedBy_d j i)
    (p : Arrow_d u θ F) (uo : M.IsOrdinal u)
    (inv : ∀ x t, Rd_entry_d x t F → Rd_entry_d t x j) :
    TraceRead_d (pairs Z) ω κ i F := by
  intro x t e
  have tt := (p.fn.bound_l e).2
  obtain ⟨f,g,h,fg,canon⟩ := cat.collapse rev a c gr v cx dx tt (inv _ _ e) ki
  refine ⟨f,g,⟨δ,T,R,l,h⟩,canon,?_⟩
  intro b bt y by'
  have yi {z} (zb : Rd_entry_d z b F) : M.mem y i := by
    have bx := c.src (inv _ _ zb)
    have yx := injection_values rev a dx tt (c.src fg) h.2.1 bx by'
    exact trace_index c.iso ki fix _ (h.2.1.1.output_mem_of_pairMember by') yx
  refine ⟨⟨?_,fun ⟨_,m⟩ => yi m⟩,fun z zb =>
    (c.entry a (by decide) fg (inv _ _ zb) (fix _ (yi zb))).mp by'⟩
  intro m
  obtain ⟨w,wx,d⟩ := a.right (by decide) (c.src fg) (c.src (fix _ m)) by'
  obtain rfl := h.2.1.2 _ _ _ d by'
  obtain ⟨z,_,n⟩ := before_in_range c.iso p uo inv e bt wx
  exact ⟨z,n⟩

theoremₛ selected_read (base : Base Z ω κ)
    (node : Node_d (pairs Z) ω U U L B W E)
    (l : Layer_d (pairs Z) ω δ T R)
    (tu : M.mem T U) (pack : Rd_triple_d P T S A)
    (k : KPair_d M A J D) (tag : KPair_d M S G C)
    (cat : Catalog_d (pairs Z) κ θ T R C)
    (rev : ReverseTable_d (pairs Z) κ θ D)
    (r : LabelSet_d θ κ U B E P Y) (q : ChartSelection_d κ U B E P μ Y Q)
    (m : Rd_entry_d i F Q) : TraceRead_d (pairs Z) ω κ i F := by
  obtain ⟨n,_,p,pp,X,V,j,h,iso,tr,fix,ki,inv⟩ := (q _ _).mp m
  obtain ⟨⟨_,_,v,c⟩,a,_⟩ := layer_chart base.hw node h iso tr
  obtain ⟨_,sx,ax⟩ := hull_triple base.hw node pack h pp
  have cx := (a.kpair (by decide) sx tag).2
  have dx := (a.kpair (by decide) ax k).2
  obtain ⟨_,u⟩ := node.2.1
  have gr := l.grows u base.hw (l.strict u base.hw tu)
  obtain ⟨_,_,_,_,chart⟩ := (r _ _).mp n
  exact cat.read rev l gr a c v cx dx ki fix chart.arrow.2 (base.ord.mem chart.arrow.1) inv

end InfinitaryCombinatorics.Jensen.Morass
