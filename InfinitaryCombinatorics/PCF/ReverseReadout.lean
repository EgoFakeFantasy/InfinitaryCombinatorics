import InfinitaryCombinatorics.PCF.ReverseReadings

/-!
# Arbitrary proper mixed laws under the exact site constraint
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
  {f : ℕ → Cardinal.{u}} {o : A → Point δ} {y : A → ℕ}
theorem ReversalPacket.mixed (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) (hA : #A ≤ δ) (hp : J'.IsProper)
    (hs : U.Le (J'.pushforward o)) (hb : J'.Eventually fun x => y x < B (o x)) :
    ReverseReadings k i J' (z ∘ o) o (fun x => s (m (y x)) (o x)) (m ∘ y) (r ∘ y) := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) v.cut.strict_limit)
  have hχ := h.continuous.singular h.strict hi h.uncountable (h.large i)
  have ha := h.row_floor_matrix hχ
  have he : J'.Eventually fun x => ReversalCell k G i s (m (y x)) (r (y x))
      (z (o x)) (o x) := by
    apply J'.eventually_mono (J'.eventually_and (show J'.Eventually (fun x =>
      z (o x) ∈ E ∧ z (o x) < o x ∧
      ∀ t < B (o x), ReversalCell k G i s (m t) (r t) (z (o x)) (o x))
      from hs _ v.selected) hb)
    exact fun _ hx => hx.1.2.2 _ hx.2
  have hl (ρ) (hρ : ρ < k i) : J'.Eventually (fun x => ρ < k (z (o x))) :=
    hs _ (v.left_base h _ hρ)
  have hc (ρ) (hρ : ρ < k i) : J'.Eventually (fun x => ρ < k (o x)) :=
    hs _ (v.cut.base_trace h _ hρ)
  refine ⟨J'.eventually_mono he (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩),?_,?_,?_⟩
  · have hu : FloorVisit (k i) (rowArray k) G J' (r ∘ y)
        (fun x => (z (o x),m (y x)+1)) :=
      ⟨hp,h.array_small hA,fun ρ hρ => J'.eventually_mono (hl _ hρ) fun x hx =>
        hx.trans (lt_finStep_succ _ (m (y x))),J'.eventually_mono he fun _ hx => hx.2.2.2.2.1⟩
    exact fun _ => hu.read_iff ha
  · have hu : FloorVisit (k i) (rowArray k) G J' (r ∘ y)
        (fun x => (s (m (y x)) (o x),m (y x)+1)) := by
      refine ⟨hp,h.array_small hA,?_,J'.eventually_mono he fun _ hx => hx.2.2.2.2.2.1⟩
      exact fun _ hρ => J'.eventually_mono (J'.eventually_and (hc _ hρ) he)
        fun x hx => (hx.1.trans (h.strict hx.2.2.1)).trans (lt_finStep_succ _ (m (y x)))
    exact fun _ => hu.read_iff ha
  intro hg τ ht
  exact h.double_bound (p := fun x => (o x,m (y x)+1)) hχ hA hp hg
    (fun _ hρ => J'.eventually_mono (hc _ hρ) fun x hx => hx.trans (lt_finStep_succ _ (m (y x))))
    (J'.eventually_mono he fun _ hx => hx.2.2.2.2.2.2) ht

end InfinitaryCombinatorics.PCF
