import InfinitaryCombinatorics.Forcing.StemOrder

/-! Build the orders and the requirement tables simultaneously.
The recursion queries only earlier coordinates. The count of all real
names is obtained after proving Knaster, independently of the tables. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

variable {I : Type} {F : I → Rule I} {A : Set I} {o : Preorder (Raw I)}

abbrev Reals (o : Preorder (Raw I)) :=
  {v : ℕ → ℕ → Completion (Stage o) // PartitionName v}

theorem name_count (ord : o.le = Ext F A) (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    #(ℕ → ℕ → Completion (Stage o)) ≤ #I := by
  have b : #(Stage o) + 1 ≤ #I := (add_le_add (size o big) (one_le_aleph0.trans big)).trans_eq
    (add_eq_self big)
  have c := (knaster ord).ccc.size.trans ((power_le_power_right b).trans_eq pow)
  exact count_sequences (count_sequences c pow) pow

/-- Exact interpretation of digit promises by an enumeration of all
Baire names, allowing repetitions. -/
def Interprets (R : ℕ → ℕ → Prop) (o : Preorder (Raw I)) (f : Rule I) :=
  ∃ e : I → Reals o, Function.Surjective e ∧
    ∀ p j n a, f p j n a ↔ cone (cond o p) ≤ event ((e j).val n) (fun b => R b a)

variable {R : ℕ → ℕ → Prop}

theorem table (ord : o.le = Ext F A) (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    (R : ℕ → ℕ → Prop) : ∃ f : Rule I, Interprets R o f := by
  classical
  haveI : Nonempty (Reals o) :=
    ⟨⟨_,check_partition (B := Completion (Stage o)) (fun _ : ℕ => (0 : ℕ))⟩⟩
  have le : #(Reals o) ≤ #I := (mk_subtype_le _).trans (name_count ord big pow)
  obtain ⟨d⟩ := (show Nonempty (Reals o ↪ I) from le)
  let e := Function.invFun d
  exact ⟨fun p j n a => cone (cond o p) ≤ event ((e j).val n) (fun b => R b a),
    e,Function.invFun_surjective d.injective,fun _ _ _ _ => Iff.rfl⟩

variable [LinearOrder I]

def Correct (R : ℕ → ℕ → Prop) (F : I → Rule I) (i : I) :=
  ∃ o : Preorder (Raw I), o.le = Ext F (Iio i) ∧ Interprets R o (F i)

theorem order_exists (init : IsLowerSet A) (h : ∀ i ∈ A, Correct R F i) :
    ∃ o : Preorder (Raw I), o.le = Ext F A := by
  have mono : ∀ i ∈ A, ∀ p q, Ext F (Iio i) p q →
      ∀ j n a, F i q j n a → F i p j n a := by
    intro i hi p q l j n a t
    obtain ⟨o,ord,e,_,eq⟩ := h i hi
    have le : cond o p ≤ cond o q := by
      change o.le p q
      rwa [ord]
    exact (eq _ _ _ _).mpr ((cone_mono le).trans ((eq _ _ _ _).mp t))
  exact ⟨{ le := Ext F A, le_refl := Ext.refl,
           le_trans := fun _ _ _ => Ext.trans init mono },rfl⟩

omit [LinearOrder I] in
private theorem ext_eq {G : I → Rule I} (same : ∀ i ∈ A, F i = G i) :
    Ext F A = Ext G A := by
  funext p q
  apply propext
  unfold Ext
  exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]

/-- The resulting order is defined on raw finite support conditions.
Each side condition at i codes a real in the completion through stages < i. -/
theorem exists_rules [WellFoundedLT I] (R : ℕ → ℕ → Prop)
    (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) : ∃ F : I → Rule I, ∀ i, Correct R F i := by
  classical
  let initialRules (i : I) (v : ∀ j : I, j < i → Rule I) : I → Rule I :=
    fun j => if h : j < i then v j h else fun _ _ _ _ => False
  have step (i : I) (v : ∀ j : I, j < i → Rule I) :
      ∃ f : Rule I, (∀ j < i, Correct R (initialRules i v) j) →
        ∃ o : Preorder (Raw I), o.le = Ext (initialRules i v) (Iio i) ∧ Interprets R o f := by
    by_cases h : ∀ j < i, Correct R (initialRules i v) j
    · obtain ⟨o,ord⟩ := order_exists (A := Iio i) (isLowerSet_Iio i) h
      obtain ⟨f,hf⟩ := table ord big pow R
      exact ⟨f,fun _ => ⟨o,ord,hf⟩⟩
    exact ⟨fun _ _ _ _ => False,fun t => (h t).elim⟩
  choose pick spec using step
  let G : I → Rule I := wellFounded_lt.fix pick
  refine ⟨G,fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let v := fun j (_ : j < i) => G j
    have same (j : I) (l : j < i) : initialRules i v j = G j := dif_pos l
    have prev (j : I) (l : j < i) : Correct R (initialRules i v) j := by
      obtain ⟨o,ord,t⟩ := ih j l
      exact ⟨o,ord.trans (ext_eq fun _ lt => (same _ (lt_trans lt l)).symm),
        (same j l).symm ▸ t⟩
    obtain ⟨o,ord,t⟩ := spec i v prev
    have eq : G i = pick i v := WellFounded.fix_eq wellFounded_lt pick i
    exact ⟨o,ord.trans (ext_eq same),eq.symm ▸ t⟩

end InfinitaryCombinatorics.Forcing.StemIteration
