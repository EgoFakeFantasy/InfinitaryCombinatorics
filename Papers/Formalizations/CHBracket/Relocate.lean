import Formalizations.CHBracket.MoveOrder

/-!
# Reconstructing a condition on a different well-order

Coordinates outside the image of the recorded data are identities.
In an input to the old chart, coordinates outside the recorded data
can be held constant, which preserves the dependence on initial segments.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}

namespace Place

def decode (S : Set Λ) (e : Λ → Γ) (y : A Γ) : A Λ :=
  fun i => if i ∈ S then y (e i) else default

omit [LinearOrder Λ] [LinearOrder Γ] [OrderBot Λ] [OrderBot Γ] in
theorem decode_cont (S : Set Λ) (e : Λ → Γ) : Continuous (decode S e) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [decode,ite_eq_left hi]
    exact continuous_apply _
  simp only [decode,ite_eq_right hi]
  exact continuous_const

omit [LinearOrder Λ] [LinearOrder Γ] [OrderBot Λ] [OrderBot Γ] in
theorem decode_here {i} (hi : i ∈ S) (y : A Γ) : decode S e y i = y (e i) :=
  ite_eq_left hi

omit [LinearOrder Λ] [LinearOrder Γ] [OrderBot Λ] [OrderBot Γ] in
theorem decode_eq {x : A Λ} {y : A Γ} (h : Coords S e x y) : EqOn x (decode S e y) S :=
  fun _ hi => (h _ hi).trans (decode_here hi y).symm

theorem earlier (l : Place S e) {i} (hi : i ∈ S) {x y : A Γ} (h : Prev (e i) x y) :
    Prev i (decode S e x) (decode S e y) := by
  intro j hj
  by_cases a : j ∈ S
  · rw [decode_here a,decode_here a,h _ ((l.lt _ a _ hi).mpr hj)]
  simp [decode,a]

theorem function (l : Place S e) (p : Iter Λ) [WellFoundedLT Γ] :
    ∃ f : A Γ → A Γ, ChartMap f ∧ (∀ j ∉ e '' S, ∀ y, f y j = y j) ∧
      ∀ i ∈ S, ∀ y, f y (e i) = p.f (decode S e y) i := by
  let f (y : A Γ) (j : Γ) :=
    if j ∈ e '' S then p.f (decode S e y) (Function.invFunOn e S j) else y j
  have yes (i) (hi : i ∈ S) (y : A Γ) : f y (e i) = p.f (decode S e y) i := by
    simp only [f,ite_eq_left (mem_image_of_mem _ hi),l.inj.leftInvOn_invFunOn hi]
  have no (j) (hj : j ∉ e '' S) (y : A Γ) : f y j = y j := ite_eq_right hj
  have cont : Continuous f := by
    refine continuous_pi fun j => ?_
    by_cases h : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := h
      simp only [yes i hi]
      exact (continuous_apply _).comp (p.chart.cont.comp (decode_cont _ _))
    simp only [no _ h]
    exact continuous_apply j
  refine ⟨f,⟨Tri.build cont ?_,?_⟩,no,yes⟩
  · intro j x y h
    by_cases a : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := a
      rw [yes _ hi,yes _ hi,p.chart.fiber (l.earlier hi h),decode_here hi,decode_here hi]
    rw [no _ a,no _ a]
  intro x y j n h u
  by_cases a : j ∈ e '' S
  · obtain ⟨i,hi,rfl⟩ := a
    rw [yes _ hi,yes _ hi]
    apply p.chart.lip (l.earlier hi h)
    rwa [decode_here hi,decode_here hi]
  rwa [no _ a,no _ a]

theorem payment (l : Place S e) (h : Controls p S) (j : Γ) (ν : OmegaOne) :
    ∃ f : A Γ → Chip j,
      Flat f ∧ (∀ x y, Same j x y → f x = f y) ∧
      ((j,ν) ∉ slots e '' p.dom → ∀ y, f y = default) ∧
      ∀ i ∈ S, e i = j → ∀ y, (f y).val = e (p.pay i ν (decode S e y)).val := by
  by_cases a : j ∈ e '' S
  · obtain ⟨i,hi,rfl⟩ := a
    let f (y : A Γ) : Chip (e i) := ⟨e (p.pay i ν (decode S e y)).val,
      (l.le (h.values _ _ _) hi).mpr (p.pay _ _ _).below⟩
    refine ⟨f,fun y => ?_,fun x y eq => ?_,fun bad y => ?_,fun k hk eq y => ?_⟩
    · exact ((p.flat i ν).comp (decode_cont S e) y).mono fun _ u =>
        Chip.ext (congrArg (e ∘ Chip.val) u)
    · have same := (l.earlier hi eq.prev).same
        (by rw [decode_here hi,decode_here hi,eq _ le_rfl])
      exact Chip.ext (congrArg (e ∘ Chip.val) (p.early _ _ _ _ same))
    · have out : (i,ν) ∉ p.dom := fun a => bad ⟨(i,ν),a,rfl⟩
      apply Chip.ext
      change e (p.pay i ν _).val = ⊥
      rw [p.unused _ _ out]
      exact l.zero
    have ki := l.inj hk hi eq
    subst k
    rfl
  exact ⟨fun _ => default,flat_const _,fun _ _ _ => rfl,fun _ _ => rfl,
    fun _ hi eq => (a ⟨_,hi,eq⟩).elim⟩

theorem move (l : Place S e) (h : Controls p S) [WellFoundedLT Γ] : ∃ q, Moves p q S e := by
  obtain ⟨f,chart,no,yes⟩ := l.function p
  choose pay flat early unused value using l.payment h
  let q : Iter Γ :=
    { supp := e '' p.supp
      small := p.small.image e
      bounded := fun _ _ => WithTop.coe_lt_top _
      f := f
      chart := chart
      fixed := by
        intro j a y
        by_cases k : j ∈ e '' S
        · obtain ⟨i,hi,rfl⟩ := k
          rw [yes _ hi,p.fixed _ (fun b => a (mem_image_of_mem _ b)),decode_here hi]
        exact no _ k _
      dom := slots e '' p.dom
      count := p.count.image _
      active := by
        rintro _ ⟨a,ha,rfl⟩
        exact ⟨_,p.active a ha,rfl⟩
      pay := pay
      unused := unused
      early := early
      flat := flat }
  refine ⟨q,h,l,rfl,rfl,fun x y c i hi => ?_,fun x y c i hi ν => ?_⟩
  · exact (h.outputs _ _ (decode_eq c) hi).trans (yes _ hi _).symm
  rw [h.payments _ _ (decode_eq c)]
  exact (value _ ν i hi rfl y).symm

end Place

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
