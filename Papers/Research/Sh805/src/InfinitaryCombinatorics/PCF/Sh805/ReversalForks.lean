import InfinitaryCombinatorics.PCF.Sh805.ReversalPackets

/-!
# The remaining alternatives on the original addresses

The alternative is necessary under failure of the terminal club
conclusion. Neither branch is ruled out here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section ReverseReadings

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

noncomputable def movingRow (k : Point δ → Cardinal.{u}) (l : A → Point δ) (n : A → ℕ)
    (x : A) := finStep (k (l x)) (n x + 1)

structure ReverseReadings (k : Point δ → Cardinal.{u}) (i : Point δ) (J' : Ideal A)
    (l o v : A → Point δ) (n r : A → ℕ) : Prop where
  order : J'.Eventually fun x => l x < o x ∧ o x < v x ∧ v x < i ∧
    omegaStep (k (o x)) ≤ k (v x)
  left : ∀ τ, HasTrueCofinality (frame (movingRow k l n) J') (length τ) ↔
    FloorReading (k i) J' r τ
  right : ∀ τ, HasTrueCofinality (frame (movingRow k v n) J') (length τ) ↔
    FloorReading (k i) J' r τ
  middle : HeightDiverges J' n → ∀ τ, HasTrueCofinality (frame (movingRow k o n) J')
    (length τ) → omegaStep (omegaStep (k i)) < τ

theorem ReversalPacket.left_base (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) : ∀ ρ < k i, U.Eventually fun j => ρ < k (z j) := by
  intro ρ hρ
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) v.cut.strict_limit)
  obtain ⟨j,hj,hk⟩ := h.continuous i hi ρ hρ
  exact U.eventually_mono (v.earlier _ hj) fun _ hx => hk.trans (h.strict hx)

end ReverseReadings

section ReverseReadout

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

end ReverseReadout

section ReverseEscape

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

theorem ReversalPacket.escape (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) (hA : #A ≤ δ) (hp : J'.IsProper)
    (hs : U.Le (J'.pushforward o)) (hb : J'.Eventually fun x => y x < B (o x))
    (hy : HeightDiverges J' y) :
    HeightDiverges J' (m ∘ y) ∧
    HasTrueCofinality (frame (movingRow k (z ∘ o) (m ∘ y)) J') (length (horizontalRow k 0 i)) ∧
    HasTrueCofinality (frame (movingRow k (fun x => s (m (y x)) (o x)) (m ∘ y)) J')
      (length (horizontalRow k 0 i)) ∧
    ∀ τ, HasTrueCofinality (frame (movingRow k o (m ∘ y)) J') (length τ) →
      omegaStep (omegaStep (k i)) < τ := by
  have hm : HeightDiverges J' (m ∘ y) := fun n => J'.eventually_mono (hy n)
    fun _ hx => hx.trans (v.increasing _)
  have hr : HeightDiverges J' (r ∘ y) := fun n => J'.eventually_mono (hm n)
    fun x hx => hx.trans_le (v.fixed (y x)).level
  have hw := v.mixed h hA hp hs hb
  exact ⟨hm,(hw.left _).mpr (Or.inr ⟨hr,rfl⟩),(hw.right _).mpr (Or.inr ⟨hr,rfl⟩),
    hw.middle hm⟩

end ReverseEscape

section OriginalFork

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

structure OriginalFork (k : Point δ → Cardinal.{u}) (E T : Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (z t : Point δ → Point δ) (g : Point δ → ℕ)
    (τ : Cardinal.{u}) : Prop where
  cut : CutLaw T i U
  diverge : HeightDiverges U g
  source : ∀ j < i, U.Eventually fun l => j < z l
  ordered : U.Eventually fun j =>
    z j ∈ E ∧ z j < j ∧ j < t j ∧ t j < i ∧ omegaStep (k j) ≤ k (t j)
  left : HasTrueCofinality (frame (movingRow k z g) U) (length (horizontalRow k 0 i))
  centre : HasTrueCofinality (frame (pairedRow k g) U) (length τ)
  right : HasTrueCofinality (frame (movingRow k t g) U) (length (horizontalRow k 0 i))
  gap : omegaStep (omegaStep (k i)) < τ

theorem ReversalPacket.fork (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) : ∃ t g τ, OriginalFork k E T i U z t g τ := by
  let y (j : Point δ) := B j - 1
  have hd : HeightDiverges U y := by
    intro n
    apply U.eventually_mono (v.budget (n+1))
    intro j hj
    dsimp [y]
    omega
  have hb : U.Eventually (fun j => y j < B j) :=
    U.eventually_mono (v.budget 0) fun j hj => Nat.sub_lt hj Nat.one_pos
  have hs : U.Le (U.pushforward id) := fun _ hx => hx
  have ha := (mk_ord_toType δ).le
  have hw := v.mixed h ha v.cut.ultra.1 hs (y := y) hb
  obtain ⟨hm,hl,hr,hc⟩ := v.escape h ha v.cut.ultra.1 hs (y := y) hb hd
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed
    (fun j => rowArray_regular h.aleph (j,m (y j)+1)) v.cut.ultra
  exact ⟨fun j => s (m (y j)) j,m ∘ y,τ,v.cut,hm,v.earlier,
    U.eventually_mono (U.eventually_and v.selected hw.order) (fun _ hx => ⟨hx.1.1,hx.2⟩),
    hl,ht,hr,hc _ ht⟩

end OriginalFork

section ReversalForkAlternatives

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

def ForkSites (k : Point δ → Cardinal.{u}) (E T : Set (Point δ)) : Set (Point δ) :=
  {i | ∃ U a z t g τ, U ∈ HighContact k T a i ∧ OriginalFork k E T i U z t g τ}

theorem ReversalSystem.forks (v : ReversalSystem k μ E T D a W s)
    (h : CutRowData k μ G C) (hS : S ⊆ T) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary (ForkSites k E S) := by
  refine stationary_mono ?_ (v.witness hS hs)
  rintro i ⟨_,U,b,hb,hr⟩
  have u : U ∈ HighContact k T b i := ⟨hb.1.enlarge hS,hb.2⟩
  obtain ⟨m,r,f,B,z,p⟩ := v.inner.packet h u hr
  obtain ⟨t,g,τ,w⟩ := p.fork h
  exact ⟨U,b,z,t,g,τ,hb,hb.1,w.diverge,w.source,w.ordered,w.left,w.centre,w.right,w.gap⟩

theorem FiniteRowClub.fork_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ E T, PcfProject.Stationary E ∧ PcfProject.Stationary T ∧
        ∀ S ⊆ T, PcfProject.Stationary S → PcfProject.Stationary (ForkSites k E S) := by
  rcases hf.reversal_alternatives hm hd hu hk hb hg hc he hw hbad with
    hv | ⟨C,E,G,d,T,D,a,W,s,h,_,v⟩
  · exact .inl hv
  exact .inr ⟨E,T,v.source,v.middle,fun _ hS hs => v.forks h hS hs⟩

end ReversalForkAlternatives

end InfinitaryCombinatorics.PCF
