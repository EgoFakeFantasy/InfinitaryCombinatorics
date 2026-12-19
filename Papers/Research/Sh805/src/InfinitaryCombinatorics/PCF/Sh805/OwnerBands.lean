import InfinitaryCombinatorics.PCF.Sh805.OwnerEndpoints

/-!
# Simultaneous owner spectra

The outer law must extend the original one. Read the request rank only
inside the common owner budget, which grows along the original ladder.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section OwnerSamples

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}

theorem owner_eventually_below {P₀ : ℕ → Point δ → Prop}
    (h₀ : ∀ n, J.Eventually (P₀ n)) (s : ℕ) :
    J.Eventually fun j => ∀ m ≤ s, P₀ m j := by
  induction s with
  | zero =>
    refine J.eventually_mono (h₀ 0) fun j hj m hm => ?_
    rw [Nat.eq_zero_of_le_zero hm]
    exact hj
  | succ s ih =>
    refine J.eventually_mono (J.eventually_and ih (h₀ (s+1))) fun j hj m hm => ?_
    rcases hm.eq_or_lt with rfl|h'
    · exact hj.2
    exact hj.1 _ (Nat.le_of_lt_succ h')

structure OwnerTest (d : ℕ → ProfileRequest k e x L c a R)
    (g : ℕ → Point δ → Ordinal.{u}) (η : ℕ → Point δ → Cardinal.{u})
    (Z : Set (Point δ)) (q : Point δ → Point δ) (m n : ℕ) (j : Point δ) : Prop where
  actual : NativeEndpoint (d m) (g m) j (η m j)
  profile : ownerSpectrum Z q (endpointCofs (g m)) j =
    insert (η m j) (endpointCofs (g m) '' ownerPacket Z q j)
  raw : ownerSpectrum Z q (horizontalRow k n) j =
    insert (L n j) (horizontalRow k n '' ownerPacket Z q j)
  avoid : Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
    (ownerSpectrum Z q (horizontalRow k n) j)
  separate : (d m).rank ≠ (d n).rank →
    Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
      (ownerSpectrum Z q (endpointCofs (g n)) j)

theorem SharedCutWitness.owner_test (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hs : ∀ m, EndpointSource (d m) i q (g m) (η m))
    (m n : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually (OwnerTest d g η Z q m n) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hx : J.Eventually fun j => (d m).rank ≠ (d n).rank →
      Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
        (ownerSpectrum Z q (endpointCofs (g n)) j) := by
    by_cases hm : (d m).rank = (d n).rank
    · exact J.eventually_of_forall fun _ h' => (h' hm).elim
    exact J.eventually_mono (w.apart v (m := m) (n := n) hm) fun _ ha _ => ha
  have he : J.Eventually (· ∈ range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => mem_range_self m
  have hv := w.apart_raw v hk (m := m) (d m).late n
  apply J.eventually_mono (J.eventually_and he (J.eventually_and
    (w.profile_packet v (m := m) (hs m)) (J.eventually_and hv hx)))
  rintro j ⟨hj,⟨ht,hy⟩,ha,hb⟩
  exact ⟨ht,hy,w.original_packet v hk hj n,ha,hb⟩

structure OwnerBands (i : Point δ) (d : ℕ → ProfileRequest k e x L c a R)
    (g : ℕ → Point δ → Ordinal.{u}) (η : ℕ → Point δ → Cardinal.{u})
    (Z : Set (Point δ)) (q : Point δ → Point δ) (h u : Point δ → ℕ) : Prop where
  source : ∀ m, EndpointSource (d m) i q (g m) (η m)
  grow : HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) u
  budget : ∀ j, u j ≤ h j
  tests : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
    ∀ m ≤ u j, ∀ n ≤ u j, OwnerTest d g η Z q m n j

theorem SharedCutWitness.bands (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hs : ∀ m, EndpointSource (d m) i q (g m) (η m)) :
    ∃ u, OwnerBands i d g η Z q h u := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let P₀ (s : ℕ) (j : Point δ) := ∀ m ≤ s, ∀ n ≤ s, OwnerTest d g η Z q m n j
  have ht (s) : J.Eventually (P₀ s) :=
    owner_eventually_below (P₀ := fun m j => ∀ n ≤ s, OwnerTest d g η Z q m n j)
      (fun m => owner_eventually_below (w.owner_test v hk hs m) s) s
  obtain ⟨u,hu,hv⟩ := ladder_screen_ceiling w.source.increasing.injective ht
  refine ⟨fun j => min (u j) (h j),hs,?_,fun _ => min_le_right _ _,?_⟩
  · exact fun n => J.eventually_mono (J.eventually_and (hu n) ((w.owner_growth v) n))
      fun _ hh => lt_min hh.1 hh.2
  exact J.eventually_mono hv fun _ hj => hj _ (min_le_left _ _)

theorem OwnerTest.endpoint_mem (w : OwnerTest d g η Z q m n j) :
    η m j ∈ ownerSpectrum Z q (endpointCofs (g m)) j := by
  rw [w.profile]
  exact Set.mem_insert _ _

theorem OwnerBands.inj (w : OwnerBands i d g η Z q h u) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      ∀ m ≤ u j, ∀ n ≤ u j, η m j = η n j → (d m).rank = (d n).rank := by
  refine ((Ideal.finiteSet ℕ).pushforward e).eventually_mono w.tests ?_
  intro j hj m hm n hn he
  by_contra hne
  have ht := hj m hm n hn
  exact Set.disjoint_left.mp (ht.separate hne) ht.endpoint_mem
    (he.symm ▸ (hj n hn n hn).endpoint_mem)

theorem EndpointSource.regular {d₀ : ProfileRequest k e x L c a R}
    {g₀ : Point δ → Ordinal.{u}} (hs : EndpointSource d₀ i q g₀ p) :
    ∀ j, (p j).IsRegular := by
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hs
  exact endpointCofs_regular _

theorem OwnerBands.read (w : OwnerBands i d g η Z q h u)
    (hw : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (ht : J.Eventually fun j => t j ≤ u j) :
    HasTrueCofinality (frame (fun j => η (t j) j) J) (length τ) ↔
      FloorReading (k i) J (fun j => (d (t j)).rank) τ := by
  have hp (j) := (w.source (t j)).regular j
  have ht' : J.Eventually fun j => t j ≤ h j :=
    J.eventually_mono ht fun j h' => h'.trans (w.budget j)
  apply hw.select_spectra v hj he hp ht'
  have ha := he _ w.tests
  exact J.eventually_mono (J.eventually_and ha ht)
    fun _ h' => (h'.1 _ h'.2 _ h'.2).endpoint_mem

theorem SharedCutWitness.owner_spectra
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g Z H η u, (∀ m, (d m).Hit i q (g m)) ∧
      ProfileRectangle k i Y Z e x q H (fun m => (d m).rank) g ∧
      OwnerBands i d g η Z q H u := by
  obtain ⟨g,hg,_,Z,H,hz⟩ := w.profile_rectangle h hi d
  choose η he using fun m => (hg m).owner
  obtain ⟨u,hu⟩ := w.bands (d := d) hz h.aleph he
  exact ⟨g,Z,H,η,u,hg,hz,hu⟩

end OwnerSamples

end InfinitaryCombinatorics.PCF
