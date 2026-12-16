import InfinitaryCombinatorics.PCF.ObserverLabelBounds

/-!
# Domination in the actual generators, including every non-tail law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
/-- Either the actual law reads below the cut or a *single* permissible
peak generator catches its input almost everywhere. The small part is
bounded by an earlier self site's terminal value. -/
theorem ObserverCut.law_cover (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)))
    {J : Ideal (Point δ)} (hJ : J.IsUltrafilterDual)
    (hs : J.Eventually (terminalFloor k G E n ∩ Iio i : Set (Point δ)))
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) J) (length ν)) :
    ν < k i ∨ ∃ m ∈ observedHeights k G E S n, J.Eventually fun j => (j,n+1) ∈ G (w m) := by
  classical
  rcases hJ.eventually_or_eventually_not (fun j => t < j) with hh | hh
  · have hf := h.atlas.finite n hn
    obtain ⟨m,hm,he⟩ := hJ.exists_eventually_of_finset_cover
      (P := fun m j => (j,n+1) ∈ G (w m)) hf.toFinset
      (J.eventually_mono (J.eventually_and hs hh) (fun j hj => by
        obtain ⟨m,hm,he⟩ := h.late_cover hk hp hn hU hw hj.1.1 hj.2 hj.1.2
        exact ⟨m,hf.mem_toFinset.mpr hm,he⟩))
    exact Or.inr ⟨m,hf.mem_toFinset.mp hm,he⟩
  obtain ⟨l,hl,htl,hli⟩ := h.limit.2 t h.start
  exact Or.inl ((pairedRow_le_of_generator hk hp h.atlas.observer.system hJ ht
    (J.eventually_mono (J.eventually_and hs hh) (fun j hj =>
      (h.atlas.source n hn).cover l (h.atlas.sub hl) j hj.1.1
        ((le_of_not_gt hj.2).trans_lt htl)))).trans_lt (h.low l hl hli))

/-- For any reading above the cut, even the whole generator of
its actual label is included in the chosen fixed-colour generator. -/
theorem ObserverCut.label_cover (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)))
    (hs : OnSupport (pairedRow k (fun _ => n)) (terminalFloor k G E n ∩ Iio i) ν)
    (hlo : k i ≤ ν) :
    ∃ m ∈ observedHeights k G E S n, ν ≤ w m ∧ G ν ⊆ G (w m) := by
  have hG := h.atlas.observer.system
  obtain ⟨J,hJ,hneg,ht⟩ := hs
  have he : J.Eventually (terminalFloor k G E n ∩ Iio i : Set (Point δ)) :=
    (hJ.small_or_compl_small _).resolve_left hneg
  obtain ⟨m,hm,ha⟩ := (h.law_cover hk hp hn hU hw hJ he ht).resolve_left hlo.not_gt
  have hv : ν ≤ w m := pairedRow_le_of_generator hk hp hG hJ ht ha
  have hw' : w m ≤ τ := pairedRow_le_of_generator hk hp hG hU.ultra (hw m)
    (U.eventually_mono (U.eventually_and hU.sites
      (terminal_generator_large hk hp hG hU.ultra (h.terminal U hU))) fun j hj =>
      hG.transitive τ (j,0) hj.2 (h.atlas.observer.plateau.tail j (h.atlas.sub hj.1.1) m
        (hn.le.trans (h.atlas.lower n hn m hm))))
  obtain ⟨x,hx⟩ := (h.atlas.source n hn).rows ν
    (hv.trans_lt (hw'.trans_lt h.below)) ⟨J,hJ,fun hs => hneg
      (J.subset_small hs fun _ hj => hj.1),ht⟩
  have hr : rowArray k (x,n+1) = ν := hx
  have hmem : (x,n+1) ∈ pcfClosure (rowArray k) (G (w m)) := by
    change OnSupport (rowArray k) (G (w m)) (rowArray k (x,n+1))
    rw [hr]
    have hu' := hJ.pushforward (fun j => (j,n+1))
    exact ⟨_,hu',fun hs => (hu'.small_iff_not_eventually _).mp hs ha,
      (raw_height_iff hk hp hJ (fun _ => n) ν).mpr ht⟩
  exact ⟨m,hm,hv,hr ▸ hG.transitive _ (x,n+1) ((hG.closed _).subset hmem)⟩

end InfinitaryCombinatorics.PCF
