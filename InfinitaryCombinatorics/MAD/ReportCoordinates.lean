import InfinitaryCombinatorics.MAD.ReportCompactness
import InfinitaryCombinatorics.MAD.ReportSoundness
import InfinitaryCombinatorics.MAD.UniversalDetection
import InfinitaryCombinatorics.Invariants.BoundingScale

/-!
# Fixed coordinates for a question chosen by a limit

Choose the traces from the base sequence alone. The same family of 𝔟
indices works at every possible limit and for every subsequent family
of questions. No regularity of the dependence on the base point is assumed.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Filter Topology Invariants

structure ReportFamily {K : Type} [TopologicalSpace K] (u : ℕ → K) where
  trace : boundingNumber.ord.ToType → K → Set ℕ
  converges : ∀ i y, trace i y ∈ convergenceClass u y
  detects : ∀ y (S : Set ℕ), S.Infinite → S ∈ convergenceClass u y →
    ∃ i, (S ∩ trace i y).Infinite

namespace ReportFamily
variable {K : Type} [TopologicalSpace K]

/-- Use the same unbounded family to cut the countable neighborhood
chain at every point, including points with no convergent subsequence. -/
theorem exists_family [FirstCountableTopology K] (u : ℕ → K) : Nonempty (ReportFamily u) := by
  obtain ⟨f,_,_,unb⟩ := increasing_unbounded_family
  choose D dec eq using convergenceClass_chain u
  refine ⟨⟨fun i y => chainCut (D y) (f i),?_,?_⟩⟩
  · intro i y
    rw [eq y]
    exact chainCut_small (dec y) (f i)
  intro y S inf lim
  rw [eq y] at lim
  obtain ⟨_,⟨i,rfl⟩,hit⟩ := (universal_chain_cuts (dec y) f unb).detectsChain.2 S inf lim
  exact ⟨i,hit⟩

noncomputable def forSequence [FirstCountableTopology K] (u : ℕ → K) : ReportFamily u :=
  Classical.choice (exists_family u)

variable {u : ℕ → K} (R : ReportFamily u) {V : K → Type}
    (v : ∀ y, ℕ → V y)

def factor (i : boundingNumber.ord.ToType) : ReportData V := ⟨u,v,R.trace i⟩

theorem coherent (i : boundingNumber.ord.ToType) : (R.factor v i).Coherent := R.converges i

/-- One old coordinate followed by a fixed family of new coordinates. -/
def joint (n : ℕ) : K × (∀ i, (R.factor v i).Point) :=
  (u n,fun i => (R.factor v i).seq n)

variable [∀ y, TopologicalSpace (V y)] [T2Space K] [∀ y, T2Space (V y)]

/-- Under common convergence at least one factor reports. Each factor
that reports gives the same question and the same answer. -/
theorem read_next {S : Set ℕ} (inf : S.Infinite) {y : K} (base : S ∈ convergenceClass u y)
    (p : ∀ i, (R.factor v i).Point)
    (lim : ∀ i, S ∈ convergenceClass (R.factor v i).seq (p i)) :
    ∃ t : V y, S ∈ convergenceClass (v y) t ∧
      (∃ i, (R.factor v i).report (p i) = some ⟨y,t⟩) ∧
      ∀ i, (R.factor v i).report (p i) = none ∨
        (R.factor v i).report (p i) = some ⟨y,t⟩ := by
  obtain ⟨i,hit⟩ := R.detects y S inf base
  obtain ⟨t,msg⟩ := (R.factor v i).report_of_hit (y := y) (lim i) hit
  have ans : S ∈ convergenceClass (v y) t :=
    ((R.factor v i).report_sound (R.coherent v i) (lim i) msg).2.2
  refine ⟨t,ans,⟨i,msg⟩,fun j => ?_⟩
  cases e : (R.factor v j).report (p j) with
  | none => exact Or.inl rfl
  | some z =>
    rcases z with ⟨a,b⟩
    have sound := (R.factor v j).report_sound (y := a) (t := b) (R.coherent v j) (lim j) e
    have eq : a = y := convergenceClass_unique (u := u) inf sound.2.1 base
    subst a
    have same : b = t := convergenceClass_unique (u := v y) inf sound.2.2 ans
    subst b
    exact Or.inr rfl

/-- A single product limit determines the dependent answer on the same
infinite set, without passing to a further subsequence. -/
theorem read_joint {S : Set ℕ} (inf : S.Infinite) {p : K × (∀ i, (R.factor v i).Point)}
    (lim : S ∈ convergenceClass (R.joint v) p) :
    S ∈ convergenceClass u p.1 ∧ ∃ t : V p.1, S ∈ convergenceClass (v p.1) t ∧
      (∃ i, (R.factor v i).report (p.2 i) = some ⟨p.1,t⟩) ∧
      ∀ i, (R.factor v i).report (p.2 i) = none ∨
        (R.factor v i).report (p.2 i) = some ⟨p.1,t⟩ := by
  have base : S ∈ convergenceClass u p.1 :=
    fun W hw => lim _ (tendsto_def.mp (continuous_fst.tendsto p) W hw)
  refine ⟨base,R.read_next v inf base p.2 ?_⟩
  intro i W hw
  have pr : Continuous (fun q : K × (∀ j, (R.factor v j).Point) => q.2 i) :=
    (continuous_apply (A := fun j => (R.factor v j).Point) i).comp continuous_snd
  exact lim _ (tendsto_def.mp (pr.tendsto p) W hw)

end ReportFamily
end InfinitaryCombinatorics.MADTheory
