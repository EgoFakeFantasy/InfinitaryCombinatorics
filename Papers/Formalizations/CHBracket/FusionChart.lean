import Formalizations.CHBracket.Paste

/-!
# The limiting chart of a countable fusion

A point of the limiting graph is required to belong to every
eventually preserved finite restriction. Compactness gives existence.
Induction on the coordinates and the fibre Lipschitz condition give
uniqueness. Closedness of the graph then gives continuity.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {ι : Type} [LinearOrder ι]

def Band (p : Full D) (g : Guard Λ) : Set (A Λ × A Λ) :=
  {a | ∃ z, p.f z = a.2 ∧ ∀ i ∈ g.1, Agree g.2 (a.1 i) (z i)}

theorem band_closed (p : Full D) (g : Guard Λ) : IsClosed (Band p g) := by
  let B : Set (A Λ × A Λ) := {a | ∀ i ∈ g.1, Agree g.2 (a.1 i) (a.2 i)}
  have cl : IsClosed B := by
    simp only [B,Agree,ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun k =>
      isClosed_iInter fun _ => isClosed_eq ?_ ?_
    · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
    exact (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
  let f (a : A Λ × A Λ) := (a.1,p.f a.2)
  have eq : Band p g = f '' B := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨z,ez,hz⟩
      exact ⟨(x,z),hz,Prod.ext rfl ez⟩
    rintro ⟨⟨w,z⟩,e,eq⟩
    rw [← eq]
    exact ⟨z,rfl,e⟩
  rw [eq]
  exact (cl.isCompact.image
    (show Continuous f from continuous_fst.prodMk (p.chart.cont.comp continuous_snd))).isClosed

/-- The persistent chart need not be one of the sequence members.
In a transfinite recursion it can be the precondition at any earlier move. -/
structure Sequence (ι : Type) [LinearOrder ι] (D : Λ → Type) [∀ i, Inhabited (D i)] where
  a : ι → Full D
  desc : Antitone a
  protect : ∀ i n, ∃ p : Full D, ∀ᶠ j in atTop, Plan.Pure ({i},n) p (a j)

namespace Sequence
open Plan
variable (E : Sequence ι D)

def limitSet : Set (A Λ × A Λ) :=
  {z | ∀ p g, (∀ᶠ j in atTop, Pure g p (E.a j)) → z ∈ Band p g}

theorem closed : IsClosed E.limitSet := by
  simp only [limitSet,ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun g => isClosed_iInter fun _ => band_closed p g

theorem exists_at [Nonempty ι] (x : A Λ) : ∃ y, (x,y) ∈ E.limitSet := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_mapClusterPt
    (f := (atTop : Filter ι)) (u := fun j => (E.a j).f x) (by simp)
  refine ⟨y,fun p g h => ?_⟩
  by_contra bad
  have avoid : ∀ᶠ z in 𝓝 y, (x,z) ∉ Band p g :=
    (show Continuous fun z => (x,z) from continuous_const.prodMk continuous_id).continuousAt
      ((band_closed _ _).isOpen_compl.mem_nhds bad)
  obtain ⟨j,out,u⟩ := ((hy.frequently avoid).and_eventually h).exists
  exact out ⟨pull u.sub x,apply_pull _ _,u.agree x⟩

theorem read_at {x y : A Λ} (u : (x,y) ∈ E.limitSet) (i : Λ) (n : ℕ)
    {p : Full D} (h : ∀ᶠ j in atTop, Pure ({i},n) p (E.a j)) :
    ∃ z, p.f z = y ∧ Agree n (x i) (z i) := by
  obtain ⟨z,eq,good⟩ := u _ _ h
  exact ⟨z,eq,good i (Finset.mem_singleton_self _)⟩

variable {E} {x y u v : A Λ}

theorem digits (hx : (x,u) ∈ E.limitSet) (hy : (y,v) ∈ E.limitSet)
    {i : Λ} (hp : Prev i u v) {n : ℕ} (e : Agree n (x i) (y i)) : Agree n (u i) (v i) := by
  obtain ⟨p,hp'⟩ := E.protect i n
  obtain ⟨a,ha,ea⟩ := E.read_at hx _ _ hp'
  obtain ⟨b,hb,eb⟩ := E.read_at hy _ _ hp'
  rw [← ha,← hb] at hp ⊢
  exact p.chart.lip (p.chart.prev.mp hp) (ea.symm.trans (e.trans eb))

theorem reflect (hx : (x,u) ∈ E.limitSet) (hy : (y,v) ∈ E.limitSet)
    {i : Λ} (hp : Same i u v) : Same i x y := by
  intro k l
  funext n
  obtain ⟨p,hp'⟩ := E.protect k (n+1)
  obtain ⟨a,ha,ea⟩ := E.read_at hx _ _ hp'
  obtain ⟨b,hb,eb⟩ := E.read_at hy _ _ hp'
  rw [← ha,← hb] at hp
  exact (ea n (Nat.lt_succ_self n)).trans ((congrFun (p.chart.atCut.mp hp k l) n).trans
    (eb n (Nat.lt_succ_self n)).symm)

theorem preserve [WellFoundedLT Λ] (hx : (x,u) ∈ E.limitSet) (hy : (y,v) ∈ E.limitSet)
    {i : Λ} (hp : Same i x y) : Same i u v := by
  intro k l
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    funext n
    exact digits hx hy (i := k) (fun j h => ih j h (h.le.trans l)) (n := n+1)
      (by rw [hp k l]) n (Nat.lt_succ_self n)

variable (E) [Nonempty ι]

def limit (x : A Λ) := (E.exists_at x).choose

theorem mem (x : A Λ) : (x,E.limit x) ∈ E.limitSet := (E.exists_at x).choose_spec

theorem chart [WellFoundedLT Λ] : ChartMap E.limit where
  cont := by
    apply continuous_of_isClosed_graph
    have eq : Function.graph E.limit = E.limitSet := by
      ext ⟨x,y⟩
      rw [Function.mem_graph]
      constructor
      · rintro rfl; exact E.mem x
      intro h
      exact funext fun i => preserve (E.mem x) h (i := i) (fun _ _ => rfl) i le_rfl
    rw [eq]
    exact E.closed
  atCut := ⟨reflect (E.mem _) (E.mem _),preserve (E.mem _) (E.mem _)⟩
  lip := by
    intro x y i n h e
    exact digits (E.mem x) (E.mem y)
      (fun k l => preserve (E.mem x) (E.mem y) (i := k)
        (fun j r => h j (r.trans_lt l)) k le_rfl) e

end Sequence

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
