import Formalizations.KatetovMaximalMADSplitting.TreeHistory

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set MADTheory SetIdeal Cardinal

variable {P : Type} [Monoid P] (M : MapSystem P) (J : SetIdeal ℕ) (E : SIndex → Set ℕ)

noncomputable def Node.activate (a : Node M J E) (q : P) (hr : a.mask ⊆ range (M.repr q)) :
    Node M J E := by
  classical
  by_cases hq : q ∈ a.active
  · exact a
  · refine { a with
      active := insert q a.active
      contains_one := mem_insert_of_mem _ a.contains_one
      range_contains := ?_
      label := fun p => if p = q then Label.empty else a.label p
      bounded := ?_
      labelled := ?_ }
    · intro p hp
      rcases mem_insert_iff.mp hp with rfl|hp
      · exact hr
      · exact a.range_contains p hp
    · intro p
      by_cases hp : p = q
      · exact Or.inl (by simp [hp,Label.empty])
      · simpa [hp] using a.bounded p
    · intro p hp
      by_cases h : p = q
      · subst p
        rw [show (if q = q then Label.empty else a.label q) = Label.empty from ite_eq_left rfl]
        intro i
        exact i.property.elim
      · have hp' := (mem_insert_iff.mp hp).resolve_left h
        rw [show (if p = q then Label.empty else a.label p) = a.label p from ite_eq_right h]
        exact a.labelled p hp'

theorem Node.activate_mask (a : Node M J E) (q : P) (hr : a.mask ⊆ range (M.repr q)) :
    (a.activate M J E q hr).mask = a.mask := by
  classical
  simp [Node.activate]
  split <;> rfl

theorem Node.activate_strengthens (a : Node M J E) (q : P) (hr : a.mask ⊆ range (M.repr q)) :
    Node.Strengthens M J E (a.activate M J E q hr) a := by
  classical
  unfold Node.activate
  split
  · exact Node.strengthens_refl M J E a
  · rename_i hq
    refine ⟨Subset.rfl,subset_insert _ _,?_⟩
    intro p hp
    have hne : p ≠ q := fun h => hq (h ▸ hp)
    simpa [hne] using Label.extends_refl (a.label p)

theorem Node.activate_mem (a : Node M J E) (q : P) (hr : a.mask ⊆ range (M.repr q)) :
    q ∈ (a.activate M J E q hr).active := by
  classical
  unfold Node.activate
  split
  · assumption
  · exact mem_insert _ _

theorem Node.activate_finite (a : Node M J E) (q : P) (hr : a.mask ⊆ range (M.repr q))
    (ha : a.active.Finite) : (a.activate M J E q hr).active.Finite := by
  classical
  unfold Node.activate
  split
  · exact ha
  · exact ha.insert q

theorem mul_range_almost (q h : P) : SetEqFin (M.repr q '' range (M.repr h))
    (range (M.repr (q*h))) := by
  simpa only [← image_univ,image_image] using (M.mul_image q h (univ : Set ℕ)).symm

inductive Task (P : Type)
  | cut (U : Set ℕ)
  | decide (q h : P)

def Task.enabled (a : Node M J E) : Task P → Prop
  | .cut U => Forced J a.mask U
  | .decide q _ => q ∈ a.active

def Task.done (a : Node M J E) : Task P → Prop
  | .cut U => a.mask ⊆ U
  | .decide q h => a.mask ⊆ (M.repr q '' range (M.repr h))ᶜ ∨
    (q*h ∈ a.active ∧ a.mask ⊆ M.repr q '' range (M.repr h))

theorem Task.done_persists {a b : Node M J E} (h : Node.Strengthens M J E b a)
    (t : Task P) (ht : Task.done M J E a t) : Task.done M J E b t := by
  cases t with
  | cut U => exact h.1.trans ht
  | decide q k =>
    rcases ht with h'|⟨h₁,h₂⟩
    · exact Or.inl (h.1.trans h')
    · exact Or.inr ⟨h.2.1 h₁,h.1.trans h₂⟩

theorem Task.enabled_persists {a b : Node M J E} (h : Node.Strengthens M J E b a)
    (t : Task P) (ht : Task.enabled M J E a t) : Task.enabled M J E b t := by
  cases t with
  | cut U => exact forced_mono J h.1 ht
  | decide q k => exact h.2.1 ht

theorem Task.solve (hFin : ∀ s : Set ℕ, s.Finite → J.Small (· ∈ s))
    (a : Node M J E) (ha : a.active.Finite) (t : Task P) (ht : Task.enabled M J E a t) :
    ∃ b : Node M J E, Node.Strengthens M J E b a ∧ b.active.Finite ∧ Task.done M J E b t := by
  classical
  cases t with
  | cut U =>
    let hU := possible_of_forced J a.positive ht
    exact ⟨a.cut M J E U hU,a.cut_strengthens M J E U hU,ha,inter_subset_right⟩
  | decide q h =>
    let U := M.repr q '' range (M.repr h)
    by_cases hU : Possible J a.mask U
    · let c := a.cut M J E U hU
      have hc : Forced J c.mask (range (M.repr (q*h))) := by
        apply J.subset_small (hFin _ (mul_range_almost M q h).1)
        intro n hn
        exact ⟨hn.1.2,hn.2⟩
      let d := c.cut M J E (range (M.repr (q*h))) (possible_of_forced J c.positive hc)
      have hr : d.mask ⊆ range (M.repr (q*h)) := inter_subset_right
      let b := d.activate M J E (q*h) hr
      refine ⟨b,Node.strengthens_trans M J E
        (Node.activate_strengthens M J E d (q*h) hr)
        (Node.strengthens_trans M J E (Node.cut_strengthens M J E c _ _)
          (Node.cut_strengthens M J E a U hU)),Node.activate_finite M J E d (q*h) hr ha,?_⟩
      right
      refine ⟨Node.activate_mem M J E d (q*h) hr,?_⟩
      change (d.activate M J E (q*h) hr).mask ⊆ U
      rw [Node.activate_mask]
      exact inter_subset_left.trans inter_subset_right
    · have hf : Forced J a.mask Uᶜ := by
        unfold Forced Possible at *
        rw [sdiff_eq,compl_compl]
        exact not_not.mp hU
      let h := possible_of_forced J a.positive hf
      exact ⟨a.cut M J E Uᶜ h,a.cut_strengthens M J E Uᶜ h,ha,Or.inl inter_subset_right⟩

/-- The old ledger, as primitive-range and small-set records. Both ordinary
columns and tail-labelled whole sets use the same delete task. -/
structure TaskLedger where
  primitive : Set (P × Label)
  small : Set (Set ℕ × Label)
  primitive_count : ∀ l, {p : P | (p,l) ∈ primitive}.Countable
  small_count : ∀ l, {C : Set ℕ | (C,l) ∈ small}.Countable
  small_image : ∀ C l, (C,l) ∈ small → ∀ q : P, J.Small (· ∈ M.repr q '' C)

variable (L : TaskLedger M J)

def requests (a : Node M J E) : Set (Task P) :=
  {t | (∃ q ∈ a.active, ∃ i : (a.label q).dom,
      t = .cut (M.repr q '' side (E i.val) ((a.label q).bit i))) ∨
    (∃ q ∈ a.active, ∃ h l, (h,l) ∈ L.primitive ∧
      (a.label q).Extends l ∧ t = .decide q h) ∨
    (∃ q ∈ a.active, ∃ C l, (C,l) ∈ L.small ∧
      (a.label q).Extends l ∧ t = .cut ((M.repr q '' C)ᶜ))}

theorem requests_enabled (a : Node M J E) {t : Task P} (ht : t ∈ requests M J E L a) :
    Task.enabled M J E a t := by
  rcases ht with ⟨q,hq,i,rfl⟩|⟨q,hq,h,l,hl,he,rfl⟩|⟨q,hq,C,l,hl,he,rfl⟩
  · exact a.labelled q hq i
  · exact hq
  · change Forced J a.mask ((M.repr q '' C)ᶜ)
    unfold Forced
    rw [sdiff_eq,compl_compl]
    exact J.subset_small (L.small_image C l hl q) (fun _ hn => hn.2)

theorem requests_countable (hs : R0.splittingNumber = ℵ₁) (a : Node M J E)
    (ha : a.active.Finite) : (requests M J E L a).Countable := by
  have hdom (q : P) : (a.label q).dom.Countable :=
    Label.bounded_countable hs _ (a.bounded q)
  have hpref (q : P) : {l : Label | (a.label q).Extends l}.Countable :=
    Label.prefixes_countable (hdom q)
  have hbit (q : P) : (range (fun i : (a.label q).dom =>
      Task.cut (P := P) (M.repr q '' side (E i.val) ((a.label q).bit i)))).Countable := by
    let _ : Countable (a.label q).dom := hdom q
    exact countable_range _
  have hpr (q : P) : {t : Task P | ∃ h l, (h,l) ∈ L.primitive ∧
      (a.label q).Extends l ∧ t = .decide q h}.Countable := by
    apply Countable.mono (s₂ := ⋃ l ∈ {l : Label | (a.label q).Extends l},
      (fun h => Task.decide q h) '' {h : P | (h,l) ∈ L.primitive})
    · rintro _ ⟨h,l,hl,he,rfl⟩
      exact mem_iUnion₂.mpr ⟨l,he,⟨h,hl,rfl⟩⟩
    · exact (hpref q).biUnion (fun l _ => (L.primitive_count l).image _)
  have hsm (q : P) : {t : Task P | ∃ C l, (C,l) ∈ L.small ∧
      (a.label q).Extends l ∧ t = .cut ((M.repr q '' C)ᶜ)}.Countable := by
    apply Countable.mono (s₂ := ⋃ l ∈ {l : Label | (a.label q).Extends l},
      (fun C => Task.cut (P := P) ((M.repr q '' C)ᶜ)) '' {C : Set ℕ | (C,l) ∈ L.small})
    · rintro _ ⟨C,l,hl,he,rfl⟩
      exact mem_iUnion₂.mpr ⟨l,he,⟨C,hl,rfl⟩⟩
    · exact (hpref q).biUnion (fun l _ => (L.small_count l).image _)
  apply Countable.mono (s₂ := ⋃ q ∈ a.active,
    (range (fun i : (a.label q).dom => Task.cut (P := P) (M.repr q '' side (E i.val) ((a.label q).bit i))) ∪
      {t : Task P | ∃ h l, (h,l) ∈ L.primitive ∧ (a.label q).Extends l ∧ t = .decide q h} ∪
      {t : Task P | ∃ C l, (C,l) ∈ L.small ∧ (a.label q).Extends l ∧ t = .cut ((M.repr q '' C)ᶜ)}))
  · rintro t (⟨q,hq,i,rfl⟩|⟨q,hq,h,l,hl,he,rfl⟩|⟨q,hq,C,l,hl,he,rfl⟩)
    · exact mem_iUnion₂.mpr ⟨q,hq,Or.inl (Or.inl (mem_range_self _))⟩
    · exact mem_iUnion₂.mpr ⟨q,hq,Or.inl (Or.inr ⟨h,l,hl,he,rfl⟩)⟩
    · exact mem_iUnion₂.mpr ⟨q,hq,Or.inr ⟨C,l,hl,he,rfl⟩⟩
  · exact ha.countable.biUnion (fun q _ => (hbit q).union (hpr q) |>.union (hsm q))

/-- Every request is numbered at each finite-active node. Nonfinite-active
nodes are padded with no-ops; they are never used by the history construction. -/
noncomputable def requestEnumeration (hs : R0.splittingNumber = ℵ₁) (a : Node M J E) :
    ℕ → Option (requests M J E L a) := by
  classical
  by_cases ha : a.active.Finite
  · let _ : Countable (requests M J E L a) := requests_countable M J E L hs a ha
    exact (exists_surjective_nat (Option (requests M J E L a))).choose
  · exact fun _ => none

theorem requestEnumeration_surj (hs : R0.splittingNumber = ℵ₁) (a : Node M J E)
    (ha : a.active.Finite) : Function.Surjective (requestEnumeration M J E L hs a) := by
  classical
  unfold requestEnumeration
  rw [dite_eq_left ha]
  let _ : Countable (requests M J E L a) := requests_countable M J E L hs a ha
  exact (exists_surjective_nat (Option (requests M J E L a))).choose_spec

noncomputable def ledgerJobs (hs : R0.splittingNumber = ℵ₁)
    (hFin : ∀ s : Set ℕ, s.Finite → J.Small (· ∈ s)) : JobSpec M J E where
  done base k a := ∀ t, requestEnumeration M J E L hs base k = some t → Task.done M J E a t.val
  persists base k a b h hd t ht := Task.done_persists M J E h t.val (hd t ht)
  solve base k a h ha := by
    cases he : requestEnumeration M J E L hs base k with
    | none =>
      exact ⟨a,Node.strengthens_refl M J E a,ha,fun _ he' => by contradiction⟩
    | some t =>
      obtain ⟨b,hb,hbf,hbd⟩ := Task.solve M J E hFin a ha t.val
        (Task.enabled_persists M J E h t.val (requests_enabled M J E L base t.property))
      refine ⟨b,hb,hbf,fun u hu => ?_⟩
      exact Option.some.inj hu ▸ hbd

theorem ledgerJobs_serves (hs : R0.splittingNumber = ℵ₁)
    (hFin : ∀ s : Set ℕ, s.Finite → J.Small (· ∈ s))
    (T : CompletedTree M J E (ledgerJobs M J E L hs hFin))
    (s : List Bool) {t : Task P} (ht : t ∈ requests M J E L (T.nodeAt s)) :
    ∃ k, ∀ u : List Bool, s = u.take s.length → s.length < u.length → k < u.length →
      Task.done M J E (T.nodeAt u) t := by
  obtain ⟨k,hk⟩ := requestEnumeration_surj M J E L hs _ (T.finite s) (some ⟨t,ht⟩)
  refine ⟨k,fun u he hm hkk => ?_⟩
  have h := T.served u s.length hm k hkk
  rw [← he] at h
  exact h ⟨t,ht⟩ hk

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
