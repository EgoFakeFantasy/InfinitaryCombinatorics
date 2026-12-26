import Formalizations.CHBracket.Move

/-!
# Simultaneous transports preserve and reflect extension
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}

theorem Place.fill (l : Place S e) (x : A Λ) (y : A Γ) :
    ∃ z, Coords S e x z ∧ ∀ i ∉ e '' S, z i = y i := by
  let z := Function.extend (fun i : S => e i.val) (fun i => x i.val) y
  have inj : Function.Injective (fun i : S => e i.val) :=
    fun i j h => Subtype.ext (l.inj i.property j.property h)
  refine ⟨z,fun i hi => (inj.extend_apply (fun i => x i.val) y (⟨i,hi⟩ : S)).symm,?_⟩
  intro j hj
  exact Function.extend_apply' (f := fun i : S => e i.val) (fun i => x i.val) y j
    (fun h => hj ⟨h.choose.val,h.choose.property,h.choose_spec⟩)

namespace Moves

theorem monotone (m : Moves p q S e) (n : Moves r t S e) (l : p ≤ r) : q ≤ t := by
  refine ⟨by rw [n.supp,m.supp]; exact image_mono (Plan.Extends.supp l),
    by rw [n.dom,m.dom]; exact image_mono (Plan.Extends.dom l),fun y => ?_⟩
  obtain ⟨x,hx,hpay⟩ := Plan.Extends.branch l (y ∘ e)
  obtain ⟨z,hz,fix⟩ := m.into.fill x y
  refine ⟨z,funext fun j => ?_,?_⟩
  · by_cases a : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := a
      rw [← n.out _ _ hz _ hi,hx]
      exact m.out (y ∘ e) y (fun _ _ => rfl) _ hi
    rw [q.fixed _ (fun h => a (m.target.supp h)),t.fixed _ (fun h => a (n.target.supp h)),fix _ a]
  intro j ν h
  rw [n.dom] at h
  obtain ⟨⟨i,μ⟩,hi,eq⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have is : i ∈ S := n.src.supp (r.active _ hi)
  apply Chip.ext
  rw [← n.pay _ _ hz _ is,hpay _ _ hi]
  exact m.pay (y ∘ e) y (fun _ _ => rfl) _ is _

theorem reverse (m : Moves p q S e) {d : Γ → Λ} (inv : LeftInvOn d e S) :
    Moves q p (e '' S) d where
  src := m.target
  into := by
    refine ⟨(congrArg d m.into.zero.symm).trans (inv m.src.zero),?_⟩
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [inv hi,inv hj,m.into.lt i hi j hj]
  supp := by
    rw [m.supp,image_image]
    exact (show (d ∘ e) '' p.supp = p.supp from
      (Set.EqOn.image_eq (inv.eqOn.mono m.src.supp)).trans (image_id _)).symm
  dom := by
    rw [m.dom,image_image]
    have h : EqOn (slots d ∘ slots e) id p.dom :=
      fun _ v => Prod.ext (inv (m.src.supp (p.active _ v))) rfl
    exact (h.image_eq.trans (image_id _)).symm
  out y x u := by
    have c : Coords S e x y := fun i hi => by
      rw [u _ (mem_image_of_mem _ hi),inv hi]
    rintro _ ⟨i,hi,rfl⟩
    rw [inv hi]
    exact (m.out _ _ c _ hi).symm
  pay y x u := by
    have c : Coords S e x y := fun i hi => by
      rw [u _ (mem_image_of_mem _ hi),inv hi]
    rintro _ ⟨i,hi,rfl⟩ ν
    rw [inv hi,← m.pay _ _ c _ hi,inv (m.src.values _ _ _)]

theorem le_iff (m : Moves p q S e) (n : Moves r t S e) : q ≤ t ↔ p ≤ r :=
  ⟨(m.reverse m.into.inj.leftInvOn_invFunOn).monotone
    (n.reverse m.into.inj.leftInvOn_invFunOn),m.monotone n⟩

theorem congr (m : Moves p q S e) {d : Λ → Γ} (eq : EqOn e d S) : Moves p q S d where
  src := m.src
  into := ⟨(eq m.src.zero).symm.trans m.into.zero,fun i hi j hj => by
    rw [← eq hi,← eq hj,m.into.lt i hi j hj]⟩
  supp := m.supp.trans (eq.mono m.src.supp).image_eq
  dom := m.dom.trans (show EqOn (slots e) (slots d) p.dom from
    fun _ u => Prod.ext (eq (m.src.supp (p.active _ u))) rfl).image_eq
  out x y h i hi := by
    rw [← eq hi]
    exact m.out _ _ (fun j hj => by rw [eq hj,h j hj]) _ hi
  pay x y h i hi ν := by
    rw [← eq hi,← eq (m.src.values _ _ _)]
    exact m.pay _ _ (fun j hj => by rw [eq hj,h j hj]) _ hi _

theorem compose {Δ : Type} [LinearOrder Δ] [OrderBot Δ] {z : Iter Δ} {d : Γ → Δ}
    (m : Moves p q S e) (n : Moves q z (e '' S) d) : Moves p z S (d ∘ e) where
  src := m.src
  into := ⟨by simp [m.into.zero,n.into.zero],fun i hi j hj =>
    (n.into.lt _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)).trans (m.into.lt _ hi _ hj)⟩
  supp := by rw [n.supp,m.supp,image_image]; rfl
  dom := by rw [n.dom,m.dom,image_image]; rfl
  out x y h i hi := (m.out x (y ∘ d) h i hi).trans
    (n.out (y ∘ d) y (fun _ _ => rfl) _ (mem_image_of_mem _ hi))
  pay x y h i hi ν := (congrArg d (m.pay x (y ∘ d) h i hi ν)).trans
    (n.pay (y ∘ d) y (fun _ _ => rfl) _ (mem_image_of_mem _ hi) ν)

end Moves

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
