import MorassTwoSinglePoint

/-! # Room below a later row from a fixed point and a reset

A tall leg cannot keep a fixed point across a reset. Applied to a
later leg in the transport, this gives room even if the first moving
coordinate was zero and the original leg has no fixed point.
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

theoremₛ Tall_d.no_fixed_past_reset (t : Tall_d V i j f)
    (st : Stage Z V H) (jh : M.mem j H) (ik : M.mem i k)
    (stop : Reset_d V k r) (rj : M.mem r j) (xx : Rd_entry_d x x f) : False := by
  have kr := stop.1.predecessor_mem
  have kj := (st.ord.mem jh).transitive _ rj _ kr
  have rh := st.down jh rj
  have kh := st.down jh kj
  obtain ⟨_,_,p,q,d⟩ := st.factor jh ik kj t.1
  obtain ⟨_,_,u,v,a⟩ := st.factor jh kr rj q
  obtain ⟨_,_,c,l⟩ := (st.bounds jh t.1 xx).1
  have inc := Initial.inclusions st
  obtain ⟨_,i₀,e₀⟩ := st.fixed_map inc kh ik c
  obtain ⟨_,_,c',l'⟩ := (st.bounds kh i₀ (e₀ _ l)).2
  obtain ⟨_,k₀,e₁⟩ := st.fixed_map inc rh kr c'
  obtain ⟨_,_,c'',l''⟩ := (st.bounds rh k₀ (e₁ _ l')).2
  obtain ⟨_,r₀,e₂⟩ := st.fixed_map inc jh rj c''
  obtain ⟨_,w,e⟩ := st.compose jh k₀ r₀
  obtain ⟨_,_,tx⟩ := st.mid jh p q t.1 d xx
  obtain rfl := st.uniq jh ⟨_,q,tx⟩ ⟨_,w,e _ _ _ (e₁ _ l') (e₂ _ l'')⟩
  obtain ⟨_,xs,sx⟩ := st.mid jh u v q a tx
  obtain rfl := st.uniq jh ⟨_,v,sx⟩ ⟨_,r₀,e₂ _ l''⟩
  exact (t.tail st jh p q d).moves st jh stop u v a xs

theoremₛ Transport.bounds_of_later_fixed (ctx : Transport Z V H J R)
    (resets : ResetsAt_d V H)
    (later : ∀ i, M.mem i J → ∃ l, M.mem l J ∧ M.mem i l ∧
      ∀ j, M.mem j J → ∀ f, Map_d R l j f → ∃ x, Rd_entry_d x x f) :
    RowBounds_d V J R := by
  intro i a
  obtain ⟨l,b,il,all⟩ := later _ a
  obtain ⟨k,_,lk,r,rh,s⟩ := resets _ (ctx.sub _ b)
  obtain ⟨j,c,rj⟩ := ctx.cofinal _ rh
  have jh := ctx.sub _ c
  have tr := (ctx.ord.mem jh).transitive
  have lj := tr _ (tr _ rj _ s.1.predecessor_mem) _ lk
  obtain ⟨_,p⟩ := ctx.pick a b il
  obtain ⟨_,q⟩ := ctx.pick b c lj
  obtain ⟨f,m⟩ := ctx.pick a c (tr _ lj _ il)
  obtain ⟨_,xx⟩ := all _ c _ q
  have bound : ∃ z, Pt_d V j z ∧ ∀ x y, Rd_entry_d x y f → M.mem y z := by
    apply Classical.byContradiction
    intro fail
    have tall : Tall_d V i j f := ⟨ctx.leg a c m,fail⟩
    exact (tall.tail ctx.toStage jh (ctx.leg a b p) (ctx.leg b c q)
      (ctx.comp a b c p q m)).no_fixed_past_reset ctx.toStage jh lk s rj xx
  obtain ⟨_,pt,u⟩ := bound
  exact ⟨j,c,f,_,m,pt,fun _ _ h => Or.inr (u _ _ h)⟩

theoremₛ RisingTrack.bounds (h : RisingTrack V H N J P R)
    (ctx : Transport Z V H J R) (resets : ResetsAt_d V H) : RowBounds_d V J R := by
  apply ctx.bounds_of_later_fixed resets
  intro i a
  obtain ⟨l,b,il⟩ := ctx.cofinal _ (ctx.sub _ a)
  obtain ⟨x,ix⟩ := h.climb.1.get a
  obtain ⟨_,ly⟩ := h.climb.1.get b
  refine ⟨l,b,il,?_⟩
  intro j c f m
  obtain ⟨_,jz⟩ := h.climb.1.get c
  exact ⟨x,(h.step m ly jz).1 _ ((h.climb.1.strict ix ly).mp il)⟩

theoremₛ SingleMotion_d.bounds (h : SingleMotion_d V H N J P)
    (st : Limit Z V H) (tab : MotionTable_d V H P R) (resets : ResetsAt_d V H) :
    RowBounds_d V J R :=
  (h.rising tab).bounds (h.transport st tab) resets

end InfinitaryCombinatorics.Jensen.MorassTwo
