import InfinitaryCombinatorics.MAD.ReportSpace
import Mathlib.Topology.Bases

/-!
# Local convergence in the reporting space

At any boundary point, convergence of the base and the singleton tests
forces every other fibre to be inactive eventually. It is therefore
enough to follow one fibre, determined by the base limit.
-/

namespace InfinitaryCombinatorics.MADTheory.ReportData
open Set Filter Topology

variable {K : Type} {V : K → Type} (d : ReportData V) [TopologicalSpace K]

/-- The only relation required between traces and the base sequence. -/
def Coherent : Prop := ∀ y, d.P y ∈ convergenceClass d.u y

variable [T2Space K] {I : Type} {F : Filter I} {f : I → d.Point}

private theorem off_fibre (coh : d.Coherent) {y z : K} (ne : y ≠ z)
    (lim : Tendsto (d.base ∘ f) F (𝓝 y))
    (escape : ∀ n, ∀ᶠ i in F, f i ≠ .isolated n) :
    ∀ᶠ i in F, d.reading z (f i) = (false,d.v z 0) := by
  obtain ⟨U,W,hu,hw,dis⟩ := t2_separation_nhds ne
  have fin : (d.P z \ d.u ⁻¹' W).Finite := coh z W hw
  have avoid : ∀ᶠ i in F, ∀ n ∈ d.P z \ d.u ⁻¹' W, f i ≠ .isolated n :=
    (eventually_all_finite fin).mpr fun n _ => escape n
  filter_upwards [lim.eventually (show ∀ᶠ x in 𝓝 y, x ∈ U from hu),avoid] with i inside out
  change d.base (f i) ∈ U at inside
  generalize f i = p at inside out ⊢
  cases p with
  | isolated n =>
    have miss : n ∉ d.P z :=
      fun m => out n ⟨m,fun h => disjoint_left.mp dis inside h⟩ rfl
    simp [reading,miss]
  | old => rfl
  | fresh b t =>
    have nz : b ≠ z := by
      intro eq
      subst b
      exact disjoint_left.mp dis inside (mem_of_mem_nhds hw)
    simp [reading,nz]

variable [∀ y, TopologicalSpace (V y)]

private theorem bit_eventually {b : I → Bool} {c : Bool} (h : Tendsto b F (𝓝 c)) :
    ∀ᶠ i in F, b i = c :=
  h.eventually ((isOpen_discrete ({c} : Set Bool)).eventually_mem (mem_singleton _))

/-- First obtain a limit of the head. Then a limit of the single
reading over that base point suffices to recover a limit in the space. -/
theorem limit_of_local (coh : d.Coherent) {a : K × (ℕ → Bool)} {r : Bool × V a.1}
    (h : Tendsto (d.head ∘ f) F (𝓝 a))
    (hr : Tendsto (d.reading a.1 ∘ f) F (𝓝 r)) :
    ∃ p : d.Point, Tendsto f F (𝓝 p) := by
  rcases a with ⟨y,b⟩
  have test (n : ℕ) : ∀ᶠ i in F, d.signal (f i) n = b n :=
    bit_eventually (tendsto_pi_nhds.mp h.snd_nhds n)
  by_cases hit : ∃ n, b n = true
  · obtain ⟨n,hn⟩ := hit
    refine ⟨.isolated n,tendsto_const_nhds.congr' ?_⟩
    exact (test n).mono fun i hi => ((d.signal_true (f i) n).mp (hi.trans hn)).symm
  have zero : b = fun _ => false := by
    funext n
    exact Bool.eq_false_iff.mpr fun e => hit ⟨n,e⟩
  subst b
  have escape (n : ℕ) : ∀ᶠ i in F, f i ≠ .isolated n := by
    filter_upwards [test n] with i hi
    exact fun e => Bool.false_ne_true (hi.symm.trans ((d.signal_true _ n).mpr e))
  have boundary : ∃ p : d.Point, d.head p = (y,fun _ => false) ∧
      (∀ z, y ≠ z → d.reading z p = (false,d.v z 0)) ∧
      Tendsto (d.reading y ∘ f) F (𝓝 (d.reading y p)) := by
    rcases r with ⟨flag,t⟩
    cases flag with
    | false =>
      refine ⟨.old y,rfl,fun _ _ => rfl,tendsto_const_nhds.congr' ?_⟩
      exact (bit_eventually hr.fst_nhds).mono fun i hi => (d.reading_off y (f i) hi).symm
    | true =>
      refine ⟨.fresh y t,rfl,fun z ne => ?_,?_⟩
      · simp [reading,ne]
      rw [d.reading_fresh]
      exact hr
  obtain ⟨p,hp,idle,hy⟩ := boundary
  refine ⟨p,d.embedding.tendsto_nhds_iff.mpr ?_⟩
  have headLim : Tendsto (d.head ∘ f) F (𝓝 (d.head p)) := by rwa [hp]
  have each (z : K) : Tendsto (d.reading z ∘ f) F (𝓝 (d.reading z p)) := by
    rcases eq_or_ne y z with rfl | ne
    · exact hy
    rw [idle z ne]
    exact tendsto_const_nhds.congr' ((d.off_fibre coh ne h.fst_nhds escape).mono
      fun _ e => e.symm)
  exact headLim.prodMk_nhds (tendsto_pi_nhds.mpr each)

/-- The local map uses the head and just the specified fibre. -/
noncomputable def localMap (y : K) (p : d.Point) : (K × (ℕ → Bool)) × (Bool × V y) :=
  (d.head p,d.reading y p)

omit [T2Space K] in
theorem continuous_localMap (y : K) : Continuous (d.localMap y) :=
  d.continuous_head.prodMk (d.continuous_reading y)

variable [∀ y, T2Space (V y)]

theorem nhds_eq_local (coh : d.Coherent) (p : d.Point) :
    𝓝 p = comap (d.localMap (d.base p)) (𝓝 (d.localMap (d.base p) p)) := by
  let m := d.localMap (d.base p)
  let L := comap m (𝓝 (m p))
  have le : 𝓝 p ≤ L := map_le_iff_le_comap.mp ((d.continuous_localMap _).tendsto p)
  have lim : Tendsto m L (𝓝 (m p)) := tendsto_comap
  obtain ⟨q,hq⟩ := d.limit_of_local (f := id) (a := d.head p) (r := d.reading (d.base p) p)
    coh lim.fst_nhds lim.snd_nhds
  have eq : q = p := tendsto_nhds_unique (hq.mono_left le) tendsto_id
  subst q
  exact le_antisymm le (tendsto_id'.mp hq)

theorem firstCountable [FirstCountableTopology K] [∀ y, FirstCountableTopology (V y)]
    (coh : d.Coherent) : FirstCountableTopology d.Point := by
  constructor
  intro p
  rw [d.nhds_eq_local coh p]
  infer_instance

end InfinitaryCombinatorics.MADTheory.ReportData
