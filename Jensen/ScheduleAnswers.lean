import ScheduleNormalize

/-! # Exact transfer of an active batch

Strictly earlier phases justify the tests. Closure at the current
support is used only for the actual answers, so no completion of
the current phase is required. -/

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

namespace Chart
variable (h : Chart Z ω U L X V N j)
include h

theoremₛ pick_iff (pre : Prepared_d U L X n)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j)
    (inX : ∀ z, Act_d U L n i x y k a b z → M.mem z X)
    (r : Rd_entry_d z z' j) : Pick_d U L n i x y k a b z ↔ Pick_d V N n i' x' y' k' a' b' z' := by
  refine ⟨h.pick pre e f g l p q r,?_⟩
  intro t
  have test := (h.test pre e f g l p q r).mpr t.2.1
  obtain ⟨w,s⟩ := pick_ex Z h.well (h.sub _ (h.src r)) test
  obtain ⟨w',j'⟩ := h.map (inX _ (.inl s))
  have u := h.pick pre e f g l p q j' s
  exact (h.eq j' r).mpr (u.unique t h.dst) ▸ s

theoremₛ coords_iff (pre : Prepared_d U L X n) (tag : Num_d 7 n)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (inX : ∀ z, Coords_d U L i x y z → M.mem z X)
    (r : Rd_entry_d z z' j) : Coords_d U L i x y z ↔ Coords_d V N i' x' y' z' := by
  obtain ⟨a,b,c,u⟩ := normal_ex Z h.well (h.sub _ (h.src e)) (h.sub _ (h.src f))
    (h.sub _ (h.src g))
  obtain ⟨_,l⟩ := h.map (inX _ ⟨a,b,c,u,.inl rfl⟩)
  obtain ⟨_,p⟩ := h.map (inX _ ⟨a,b,c,u,.inr (.inl rfl)⟩)
  obtain ⟨_,q⟩ := h.map (inX _ ⟨a,b,c,u,.inr (.inr rfl)⟩)
  have v := h.normal (pre.access Z h.tr h.well h.sub tag) (by decide) e f g l p q u
  have eq := or_congr (h.eq r l) (or_congr (h.eq r p) (h.eq r q))
  constructor
  · rintro ⟨_,_,_,m,k⟩
    obtain ⟨rfl,rfl,rfl⟩ := u.unique Z h.well m
    exact ⟨_,_,_,v,eq.mp k⟩
  rintro ⟨_,_,_,m,k⟩
  obtain ⟨rfl,rfl,rfl⟩ := v.unique Z h.dst m
  exact ⟨_,_,_,u,eq.mpr k⟩

theoremₛ act (pre : Prepared_d U L X n)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j)
    (inX : ∀ z, Act_d U L n i x y k a b z → M.mem z X)
    (r : Rd_entry_d z z' j) :
    Act_d U L n i x y k a b z ↔ Act_d V N n i' x' y' k' a' b' z' :=
  or_congr (h.pick_iff pre e f g l p q inX r) (and_congr_right fun t =>
    h.coords_iff pre t e f g (fun _ c => inX _ (.inr ⟨t,c⟩)) r)

theoremₛ ask (pre : Prepared_d U L X n) (cp : Copies_d j p p')
    (inX : ∀ z, Ask_d U L n p z → M.mem z X) (r : Rd_entry_d z z' j) :
    Ask_d U L n p z ↔ Ask_d V N n p' z' := by
  constructor
  · rintro ⟨m,i,x,y,k,a,b,⟨u,v,w,d,t,s,f⟩,g⟩
    obtain ⟨_,u',_⟩ := cp.1 _ u
    obtain ⟨_,v',v₁⟩ := cp.1 _ v
    obtain ⟨_,w',w₁⟩ := cp.1 _ w
    obtain ⟨_,d',d₁⟩ := cp.1 _ d
    obtain ⟨_,t',t₁⟩ := cp.1 _ t
    obtain ⟨_,s',s₁⟩ := cp.1 _ s
    obtain ⟨_,f',f₁⟩ := cp.1 _ f
    have o : Inputs_d p m i x y k a b := ⟨u,v,w,d,t,s,f⟩
    have k₁ := h.act pre v₁ w₁ d₁ t₁ s₁ f₁ (fun _ a => inX _ ⟨_,_,_,_,_,_,_,o,a⟩) r
    exact ⟨_,_,_,_,_,_,_,⟨u',v',w',d',t',s',f'⟩,k₁.mp g⟩
  · rintro ⟨m,i,x,y,k,a,b,⟨u,v,w,d,t,s,f⟩,g⟩
    obtain ⟨_,u',_⟩ := cp.2 _ u
    obtain ⟨_,v',v₁⟩ := cp.2 _ v
    obtain ⟨_,w',w₁⟩ := cp.2 _ w
    obtain ⟨_,d',d₁⟩ := cp.2 _ d
    obtain ⟨_,t',t₁⟩ := cp.2 _ t
    obtain ⟨_,s',s₁⟩ := cp.2 _ s
    obtain ⟨_,f',f₁⟩ := cp.2 _ f
    have o : Inputs_d p _ _ _ _ _ _ _ := ⟨u',v',w',d',t',s',f'⟩
    have k₁ := h.act pre v₁ w₁ d₁ t₁ s₁ f₁ (fun _ a => inX _ ⟨_,_,_,_,_,_,_,o,a⟩) r
    exact ⟨_,_,_,_,_,_,_,o,k₁.mpr g⟩

theoremₛ twin (pre : Prepared_d U L X n) (cp : Copies_d j p p')
    (inX : M.MemberSubset q X) (k : Rd_triple_d e p q n) (k' : Rd_triple_d f p' q' n)
    (a : ∀ z, M.mem z q ↔ Ask_d U L n p z) (b : ∀ z, M.mem z q' ↔ Ask_d V N n p' z) :
    Twin_d j e f := by
  have eq {z z'} (r : Rd_entry_d z z' j) : M.mem z q ↔ M.mem z' q' :=
    (a z).trans ((h.ask pre cp (fun _ t => inX _ ((a _).mpr t)) r).trans (b z').symm)
  refine ⟨_,_,_,_,_,k,k',cp,?_,?_⟩
  · intro z m
    obtain ⟨_,r⟩ := h.map (inX _ m)
    exact ⟨_,(eq r).mp m,r⟩
  intro z' m
  obtain ⟨_,r⟩ := h.back ((b z').mp m).bound
  exact ⟨_,(eq r).mpr m,r⟩

end Chart


end InfinitaryCombinatorics.Jensen.Fine
