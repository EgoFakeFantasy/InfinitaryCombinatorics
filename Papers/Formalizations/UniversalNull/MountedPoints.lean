import Formalizations.UniversalNull.BirthQuotient
import Formalizations.UniversalNull.BirthForward
import Formalizations.UniversalNull.LabelAverage

/-! Resolve the other labels of a table while keeping the chosen column
and the entire forest condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u

variable {T : Type u} [CompleteBooleanAlgebra T] [Nontrivial T] {ι : Type*}
    {Z : Type*} [TopologicalSpace Z]

def basePart (U : OpenPos Z) : OpenPart Z := ⟨U.val,U.property.1⟩

def labelVal (t : Label (Point T)) : T := (stoneIso T).symm t

theorem label_read (t : Label (Point T)) : traceSet (labelVal t) = t.val :=
  congrArg Subtype.val ((stoneIso T).apply_symm_apply t)

theorem label_ne (t : Label (Point T)) (h : t.val.Nonempty) : labelVal t ≠ ⊥ := by
  intro e
  rw [← label_read t,e] at h
  simpa [traceSet] using h

abbrev OneColumn (T : Type u) [CompleteBooleanAlgebra T] := Algebra (Point T) T

def pick (i : ι) (p : Mounted (Point T) ι) : Pair (Point T) T :=
  ⟨(p.1.val,labelVal (p.2.val i)),p.1.property.1,p.1.property.2,
    label_ne _ (p.2.property i)⟩

def matchesAt (i : ι) (y : Point (OneColumn T)) (z : ι → Point T)
    (p : Mounted (Point T) ι) : Prop :=
  y (cone (pick i p)) ∧ ∀ j, j ≠ i → z j ∈ (p.2.val j).val

theorem pairMeet {p q : Pair (Point T) T} {y : Point (OneColumn T)}
    (hp : y (cone p)) (hq : y (cone q)) :
    ∃ r : Pair (Point T) T, r ≤ p ∧ r ≤ q ∧ y (cone r) := by
  have yes : y (cone p ⊓ cone q) := by rw [InfHomClass.map_inf]; exact ⟨hp,hq⟩
  have nz : cone p ⊓ cone q ≠ ⊥ := by intro e; simp [e] at yes
  obtain ⟨s,a,b⟩ := cone_compat.mp nz
  let r : Pair (Point T) T := ⟨(p.val.1 ∩ q.val.1,p.val.2 ⊓ q.val.2),
    p.property.1.inter q.property.1,s.property.2.1.mono (subset_inter a.1 b.1),
    fun e => s.property.2.2 (bot_unique ((le_inf a.2 b.2).trans_eq e))⟩
  refine ⟨r,⟨inter_subset_left,inf_le_left⟩,⟨inter_subset_right,inf_le_right⟩,
    point_mono y (cone_pair ?_) yes⟩
  exact fun t h k => cone_mono ⟨subset_inter h.1 k.1,le_inf h.2 k.2⟩

theorem resolve (i : ι) (y : Point (OneColumn T)) (z : ι → Point T) :
    ∃ x : Point (Completion (Mounted (Point T) ι)),
      ∀ p, matchesAt i y z p → x (cone p) := by
  classical
  let w := Classical.arbitrary (Point T)
  let t : Label (Point T) := ⟨univ,isClopen_univ⟩
  let u : Mounted (Point T) ι :=
    (⟨univ,isOpen_univ,⟨⟨fun _ => w⟩,trivial⟩⟩,⟨fun _ => t,fun _ => ⟨w,trivial⟩⟩)
  have top : cone (pick i u) = ⊤ := by
    apply top_unique
    apply (cone_span _).2
    rintro _ ⟨_,p,rfl⟩
    refine cone_mono ⟨subset_univ _,(trace_le _ _).mp ?_⟩
    change traceSet p.val.2 ⊆ traceSet (labelVal t)
    rw [label_read]
    exact subset_univ _
  have unit : matchesAt i y z u := ⟨by simp [top],fun _ _ => trivial⟩
  let D := {p : Mounted (Point T) ι // matchesAt i y z p}
  have meet (p q : D) : ∃ r : D, cone r.val ≤ cone p.val ⊓ cone q.val ∧ (⊤ : Prop) ⊓ ⊤ ≤ ⊤ := by
    obtain ⟨a,ap,aq,ya⟩ := pairMeet p.property.1 q.property.1
    let L (j : ι) : Label (Point T) :=
      if j = i then stoneLabel a.val.2 else
        ⟨(p.val.2.val j).val ∩ (q.val.2.val j).val,
          (p.val.2.val j).property.inter (q.val.2.val j).property⟩
    have pos (j) : (L j).val.Nonempty := by
      by_cases h : j = i
      · rw [show L j = stoneLabel a.val.2 from if_pos h]
        exact point_of_pos a.property.2.2
      simp only [L,if_neg h]
      exact ⟨z j,p.property.2 j h,q.property.2 j h⟩
    let r : Mounted (Point T) ι :=
      (⟨a.val.1,a.property.1,a.property.2.1⟩,⟨L,pos⟩)
    have re : pick i r = a := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change labelVal (L i) = a.val.2
      rw [show L i = stoneLabel a.val.2 from if_pos rfl]
      exact (stoneIso T).symm_apply_apply _
    have m : matchesAt i y z r := by
      refine ⟨by rwa [re],fun j h => ?_⟩
      change z j ∈ (L j).val
      simp only [L,if_neg h]
      exact ⟨p.property.2 j h,q.property.2 j h⟩
    have sub (j) : (L j).val ⊆ (p.val.2.val j).val ∩ (q.val.2.val j).val := by
      by_cases h : j = i
      · subst j
        rw [show L i = stoneLabel a.val.2 from if_pos rfl,← label_read (p.val.2.val i),
          ← label_read (q.val.2.val i)]
        exact subset_inter ((trace_le _ _).mpr ap.2) ((trace_le _ _).mpr aq.2)
      simp [L,h]
    exact ⟨⟨r,m⟩,le_inf (cone_mono ⟨ap.1,fun j => (sub j).trans inter_subset_left⟩)
      (cone_mono ⟨aq.1,fun j => (sub j).trans inter_subset_right⟩),le_top⟩
  obtain ⟨x,hx⟩ := extend_demands (fun p : D => cone p.val) (fun _ => (⊤ : Prop))
    ⟨⟨u,unit⟩,rfl⟩ (fun p e => (cone_pos p.val e).elim) meet
  exact ⟨x,fun p h => hx ⟨p,h⟩ trivial⟩

variable {B : Type*} [BooleanAlgebra B]

/-- An arbitrary pointwise charge on the full table is averaged down
to the chosen column. Positive lower bounds on cylinders stay positive. -/
theorem down_column [Fintype ι] {p : T → ℝ≥0∞} (hp : Charge p)
    (pos : ∀ t, t ≠ ⊥ → 0 < p t) (i : ι)
    (v : Point (Completion (Mounted (Point T) ι)) → B → ℝ≥0∞) (hv : ∀ x, Charge (v x)) :
    ∃ q : Point (OneColumn T) → B → ℝ≥0∞, (∀ y, Charge (q y)) ∧
      (∀ (r : Mounted (Point T) ι) b, (∀ j, j ≠ i → (r.2.val j).val = univ) →
        (∀ x : Point (Completion (Mounted (Point T) ι)), x (cone r) → v x b = 1) → ∀ y : Point (OneColumn T), y (cone (pick i r)) → q y b = 1) ∧
      ∀ (r : Mounted (Point T) ι) b (a : ℝ≥0∞), 0 < a →
        (∀ x : Point (Completion (Mounted (Point T) ι)), x (cone r) → a ≤ v x b) →
        ∃ d, 0 < d ∧ ∀ y : Point (OneColumn T), y (cone (pick i r)) → d ≤ q y b := by
  obtain ⟨J,one,lb⟩ := label_average hp pos ι
  choose X hX using resolve (T := T) i
  refine ⟨fun y b => J (fun z => v (X y z) b),
    fun y => average_charge J one (fun z => v (X y z)) (fun _ => hv _),?_,?_⟩
  · intro r b full all y hy
    apply average_constant J one
    exact fun z => all _ (hX y z r ⟨hy,fun j h => by rw [full j h]; exact mem_univ _⟩)
  intro r b a ha all
  obtain ⟨d,hd,low⟩ := lb r.2.val r.2.property a ha
  refine ⟨d,hd,fun y hy => low _ ?_⟩
  intro z hz
  exact all _ (hX y z r ⟨hy,fun j _ => hz j⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
