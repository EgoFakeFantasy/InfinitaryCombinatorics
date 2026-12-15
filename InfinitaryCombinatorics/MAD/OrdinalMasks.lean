import InfinitaryCombinatorics.MAD.ShelahMeeting

/-!
# Order-type-ω masks on an arbitrary countable set of indices

Guzmán, Lemma 26. For each initial section use a natural coding
and let one unbounded-family function pick finitely many points
above each finite initial batch of codes. All predecessors of any
chosen point then occur in finitely many finite batches. This avoids
assuming that a countable set in an ordinal already has type ω.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

theorem thin_type_omega {V : Set SIndex} (h : V.Infinite)
    (thin : ∀ x ∈ V, (V ∩ Iio x).Finite) : OT V = ω := by
  apply le_antisymm
  · by_contra! l
    obtain ⟨x,e⟩ := Ordinal.typein_surj ((· < ·) : V → V → Prop) l
    have ee : #(Iio x) = ℵ₀ := (congrArg Ordinal.card e).trans Ordinal.card_omega0
    have lo : #(Iio x) ≤ #↥(V ∩ Iio x.val) :=
      mk_le_of_injective (f := fun y : Iio x =>
        (⟨y.val.val,y.val.property,y.property⟩ : ↥(V ∩ Iio x.val)))
        (fun _ _ t => Subtype.ext (Subtype.ext
          (congrArg (fun z : ↥(V ∩ Iio x.val) => z.val) t)))
    exact (lt_aleph0_iff_set_finite.mpr (thin _ x.property)).not_ge (ee.symm.le.trans lo)
  · have u : ℵ₀ ≤ #V := le_of_not_gt (fun l => h (lt_aleph0_iff_set_finite.mp l))
    exact (ord_aleph0.symm.le.trans (ord_le_ord.mpr u)).trans (ord_le_type _)

theorem increasing_sample {V : Set SIndex} (h : V.Infinite) :
    ∃ g : ℕ → SIndex, StrictMono g ∧ range g ⊆ V := by
  have u : ℵ₀ ≤ #V := le_of_not_gt (fun l => h (lt_aleph0_iff_set_finite.mp l))
  have v : Ordinal.type ((· < ·) : ℕ → ℕ → Prop) ≤
      Ordinal.type ((· < ·) : V → V → Prop) := Ordinal.type_nat_lt.le.trans
    ((ord_aleph0.symm.le.trans (ord_le_ord.mpr u)).trans (ord_le_type _))
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp v
  exact ⟨fun n => (f n).val,fun _ _ l => f.map_rel_iff.mpr l,
    range_subset_iff.mpr fun j => (f j).property⟩

private noncomputable def sectionAt (W : Set SIndex) : Option W → Set SIndex
  | none => W
  | some i => W ∩ Iio i.val

private theorem section_choice (W : Set SIndex) (g : ℕ → SIndex) :
    ∃ i : Option W, sectionAt W i = {x ∈ W | ∃ n, x ≤ g n} := by
  let C := {x ∈ W | ¬ ∃ n, x ≤ g n}
  rcases C.eq_empty_or_nonempty with eq | ne
  · refine ⟨none,Subset.antisymm (fun x l => ⟨l,not_not.mp fun a => ?_⟩) (fun _ r => r.1)⟩
    exact (show x ∉ C by rw [eq]; simp) ⟨l,a⟩
  obtain ⟨i,p,m⟩ := wellFounded_lt.has_min C ne
  refine ⟨some ⟨i,p.1⟩,Subset.antisymm ?_ ?_⟩
  · exact fun x l => ⟨l.1,not_not.mp fun a => m x ⟨l.1,a⟩ l.2⟩
  rintro x ⟨l,n,q⟩
  exact ⟨l,show x < i from lt_of_not_ge (fun b => p.2 ⟨n,b.trans q⟩)⟩

private def mask (V : Set SIndex) (c : SIndex → ℕ) (f : ℕ → ℕ) : Set SIndex :=
  {x ∈ V | ∃ n : ℕ, (∀ y ∈ V, c y ≤ n → y < x) ∧ c x ≤ f n}

private theorem coded_finite {V : Set SIndex} {c : SIndex → ℕ} (h : InjOn c V)
    (n : ℕ) : {x ∈ V | c x ≤ n}.Finite := by
  apply Finite.of_finite_image _ (h.mono (show {x ∈ V | c x ≤ n} ⊆ V from fun _ t => t.1))
  exact (finite_Iic n).subset (image_subset_iff.mpr fun _ r => r.2)

private theorem mask_thin {V : Set SIndex} {c : SIndex → ℕ} (h : InjOn c V)
    (f : ℕ → ℕ) (x) (hx : x ∈ mask V c f) : (mask V c f ∩ Iio x).Finite := by
  apply ((finite_Iio (c x)).biUnion (fun n _ => coded_finite h (f n))).subset
  rintro y ⟨⟨u,n,v,r⟩,l⟩
  have b : n < c x := lt_of_not_ge fun e => (v x hx.1 e).not_ge (le_of_lt l)
  exact mem_iUnion₂.mpr ⟨n,b,u,r⟩

private theorem mask_catches {V : Set SIndex} {c : SIndex → ℕ} (h : InjOn c V)
    {F} (u : Unbounded F) {g : ℕ → SIndex} (m : StrictMono g) (r : range g ⊆ V)
    (t : ∀ x ∈ V, ∃ n, x ≤ g n) : ∃ k, (mask V c (F k) ∩ range g).Infinite := by
  have help (n : ℕ) : ∃ j, ∀ y ∈ V, c y ≤ n → y < g j := by
    choose! z hz using t
    obtain ⟨a,b⟩ := ((coded_finite h n).image z).bddAbove
    exact ⟨a+1,fun y e l => (hz y e).trans_lt
      (m (Nat.lt_succ_of_le (b ⟨y,⟨e,l⟩,rfl⟩)))⟩
  choose j w using help
  obtain ⟨k,e⟩ := u fun n => c (g (j n))
  refine ⟨k,fun fin => ?_⟩
  obtain ⟨a,b⟩ := (fin.image c).bddAbove
  apply e
  refine ⟨a,fun n l => ?_⟩
  by_contra! z
  have v := r (mem_range_self (j n))
  have p : g (j n) ∈ mask V c (F k) ∩ range g :=
    ⟨⟨v,n,w n,z.le⟩,mem_range_self _⟩
  exact (lt_irrefl _) (w n _ v ((b (mem_image_of_mem c p)).trans l))

def Hit (W : Set SIndex) (κ : Cardinal.{0}) : Prop :=
  ∃ Q : Set (Set SIndex), #Q ≤ κ ∧ (∀ Z ∈ Q, Z ⊆ W ∧ OT Z = ω) ∧
    ∀ Y ⊆ W, Y.Infinite → ∃ Z ∈ Q, (Z ∩ Y).Infinite

theorem countable_hit {W : Set SIndex} (h : W.Countable) : Hit W boundingNumber := by
  obtain ⟨c,hc⟩ := countable_iff_exists_injOn.mp h
  obtain ⟨F,u⟩ := tests_exist
  have s (i) : sectionAt W i ⊆ W := by cases i <;> simp [sectionAt]
  let d := fun p : Option W × BIndex => mask (sectionAt W p.1) c (F p.2)
  refine ⟨{Z ∈ range d | Z.Infinite},?_,?_,?_⟩
  · refine (mk_le_mk_of_subset (sep_subset _ _)).trans (mk_range_le.trans ?_)
    rw [mk_prod,lift_id,lift_id,mk_option,show #BIndex = boundingNumber from mk_ord_toType _]
    have a : #W + 1 ≤ ℵ₀ := (add_le_add_left (le_aleph0_iff_set_countable.mpr h) 1).trans
      (Cardinal.add_eq_left le_rfl one_lt_aleph0.le).le
    exact (mul_le_mul' (a.trans aleph0_lt_boundingNumber.le) le_rfl).trans_eq
      (mul_eq_self aleph0_lt_boundingNumber.le)
  · rintro _ ⟨⟨⟨i,k⟩,rfl⟩,m⟩
    exact ⟨fun _ e => s i e.1,thin_type_omega m (mask_thin (hc.mono (s i)) _)⟩
  intro Y sub inf
  obtain ⟨g,m,w⟩ := increasing_sample inf
  obtain ⟨i,r⟩ := section_choice W g
  have a : range g ⊆ sectionAt W i := by
    rw [r]
    rintro _ ⟨j,rfl⟩
    exact ⟨sub (w (mem_range_self j)),j,le_rfl⟩
  obtain ⟨k,t⟩ := mask_catches (hc.mono (s i)) u m a (by rw [r]; exact fun _ l => l.2)
  exact ⟨d (i,k),⟨mem_range_self _,t.mono inter_subset_left⟩,
    t.mono (inter_subset_inter_right _ w)⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
