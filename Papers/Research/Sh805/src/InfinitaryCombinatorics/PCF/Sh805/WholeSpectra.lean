import InfinitaryCombinatorics.PCF.Sh805.OwnerBands
import InfinitaryCombinatorics.PCF.Sh805.ProfileMenus

/-!
# A single budget for whole-support comparisons

Separate the retained original rows from unions of retained low profiles.
There is no tail restriction on the witnessing laws for these supports.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section MenuColumn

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
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}
  {V : Set (Point δ)} {F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

theorem FloorProfiles.unpadded (w : FloorProfiles k i J r g) (hi : δ < k i) (m : ℕ) :
    J.Eventually fun l => menuData k g (menuLow m l) = (g m l).cof ∧
      δ < (g m l).cof ∧ (g m l).cof < k l := by
  apply J.eventually_mono (J.eventually_and (w.low m) (w.large m _ hi))
  rintro l ⟨⟨hl,hk⟩,hd⟩
  refine ⟨?_,hd,hk⟩
  change max (Order.succ δ) (endpointCofs (g m) l) = _
  rw [hl,max_eq_right (Order.succ_le_of_lt hd)]

theorem FloorProfiles.column (w : FloorProfiles k i J r g)
    (p : MenuAtlas k i g F) (hi : δ < k i) (m : ℕ) :
    HasTrueCofinality (frame (menuData k g ∘ menuLow m) J) (length (finStep (k i) (r m+1))) := by
  apply tcf_of_eventual_eq (endpointCofs_regular _)
    (fun l => p.matrix.regular (menuLow m l)) w.proper
    (true_length_regular (endpointCofs_regular _) w.proper (w.actual m)) _ (w.actual m)
  exact J.eventually_mono (J.eventually_and (w.low m) (w.unpadded hi m))
    fun _ h' => h'.1.1.trans h'.2.1.symm

theorem MenuAtlas.push (p : MenuAtlas k i g F) (hp : J.IsProper)
    (s : Point δ → ((Point δ × ℕ) ⊕ (Point δ × ℕ)))
    (ht : HasTrueCofinality (frame (menuData k g ∘ s) J) (length τ)) :
    HasTrueCofinality (frame (menuData k g) (J.pushforward s)) (length τ) :=
  tcf_pushforward_of_small_fibres s (fun _ => rfl) p.matrix.regular
    (fun y => (mk_subtype_le (fun l => s l = y)).trans_lt (p.size y)) hp
    (true_length_regular (fun l => p.matrix.regular (s l)) hp ht) ht

theorem FloorProfiles.signed (w : FloorProfiles k i J r g)
    (p : MenuAtlas k i g F) (hi : δ < k i) (m : ℕ) :
    J.Eventually fun l => FloorPass (k i) F (r m) (menuLow m l) := by
  have hw := (p.matrix.system.readout_iff p.matrix.regular p.matrix.prog p.size w.proper
    (menuLow m)).mp (w.column p hi m)
  have ht := p.push w.proper (menuLow m) (w.column p hi m)
  have he := p.matrix.prior (w.proper.pushforward _) ht (r m)
    fun _ hq => finStep_strictMono _ (Nat.succ_lt_succ hq)
  exact J.eventually_and hw.1 he

/-- Slot zero is the raw terminal. Slot m+1 has finite exponent
a+m+2: this ensures the lower bound strictly exceeds the terminal. -/
def menuSlot (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => a+m+2

theorem FullRowsOn.above_menu (v : FullRowsOn k J i a τ) (m : ℕ) :
    ∃ ν, HasTrueCofinality (frame (horizontalRow k (menuSlot a m)) J) (length ν) ∧
      Order.succ (omegaStep (k i)) < ν := by
  cases m with
  | zero =>
    refine ⟨τ,v.1,?_⟩
    exact (show finStep (omegaStep (k i)) 1 < _ from finStep_lt_omegaStep _ _).trans v.2.1
  | succ m =>
    obtain ⟨ν,_,ht,hl⟩ := v.2.2 (a+m+1) (by omega)
    refine ⟨ν,ht,?_⟩
    exact (finStep_strictMono (omegaStep (k i)) (show 1 < a+m+1+1 by omega)).trans_le hl

theorem FullRowsOn.avoid_menu (v : FullRowsOn k J i a τ) (p : MenuAtlas k i g F)
    (hj : J.IsProper) (N m : ℕ) :
    J.Eventually fun l => menuRaw (menuSlot a m) l ∉ MenuHats (k i) F N := by
  obtain ⟨ν,ht,hh⟩ := v.above_menu m
  have hw := p.push hj (menuRaw (menuSlot a m)) ht
  exact p.matrix.cover_away (hj.pushforward _) hw hh N

def MenuEvent (k : Point δ → Cardinal.{u}) (i : Point δ) (a : ℕ)
    (g : ℕ → Point δ → Ordinal.{u}) (r : ℕ → ℕ) (Z : Set (Point δ)) (q : Point δ → Point δ)
    (u : Point δ → ℕ) (F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ)))
    (N s : ℕ) (l : Point δ) : Prop :=
  l ∈ Z ∧ s ≤ u (q l) ∧ ∀ m ≤ s,
    (menuData k g (menuLow m l) = (g m l).cof ∧ δ < (g m l).cof ∧ (g m l).cof < k l) ∧
    FloorPass (k i) F (r m) (menuLow m l) ∧
    menuRaw (menuSlot a m) l ∉ MenuHats (k i) F N

theorem FloorProfiles.event_menu (v : FloorProfiles k i J r g)
    (p : MenuAtlas k i g F) (hi : δ < k i) (hh : FullRowsOn k J i a τ)
    (hz : J.Eventually (· ∈ Z)) (hu : HeightDiverges (J.pushforward q) u) (N s : ℕ) :
    J.Eventually (MenuEvent k i a g r Z q u F N s) := by
  have hs : J.Eventually fun l => s ≤ u (q l) :=
    (J.pushforward q).eventually_mono (hu s) fun _ h' => h'.le
  refine J.eventually_and hz (J.eventually_and hs (owner_eventually_below ?_ s))
  exact fun m => J.eventually_and (v.unpadded hi m) (J.eventually_and
    (v.signed p hi m) (hh.avoid_menu p v.proper N m))

def menuSites (V : Set (Point δ)) (q : Point δ → Point δ) (t : Point δ → ℕ)
    (m : ℕ) : Set (Point δ) := {l ∈ V | 0 < t (q l) ∧ m ≤ t (q l)}

def menuPacket (V : Set (Point δ)) (q : Point δ → Point δ) (t : Point δ → ℕ)
    (m : ℕ) : Set ((Point δ × ℕ) ⊕ (Point δ × ℕ)) :=
  menuLow m '' menuSites V q t m

def menuOriginals (V : Set (Point δ)) (q : Point δ → Point δ) (t : Point δ → ℕ)
    (a : ℕ) : Set ((Point δ × ℕ) ⊕ (Point δ × ℕ)) :=
  ⋃ m, menuRaw (menuSlot a m) '' menuSites V q t m

theorem SharedCutWitness.menu_sites
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    {V₀ : ℕ → Point δ → Prop} (hv : LeafCeiling Y V i e x q t V₀)
    (m : ℕ) :
    (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually (· ∈ menuSites V q t m) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let W := J.fubini (innerCutLaw x)
  have hp : J.Eventually (· ∈ range e) := (Ideal.finiteSet ℕ).eventually_of_forall mem_range_self
  have hz : W.Eventually (· ∈ V) := J.eventually_mono hp hv.retain
  have hf := (w.retained (J := W) (fun _ hh => hh)).2
  have hh := (hv.on_law (l := id) hz hf).1
  exact W.eventually_mono (W.eventually_and hz (W.eventually_and (hh 0) (hh m)))
    fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.le⟩

theorem SharedCutWitness.menu_budget
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (p : MenuAtlas k i g F) (h₀ : CutRowData k μ G C)
    (hv : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hb : OwnerBands i d g η Z q h u)
    (vp : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
      (fun m => (d m).rank) g) (N : ℕ) :
    ∃ V t, LeafCeiling Y V i e x q t
      (MenuEvent k i a g (fun m => (d m).rank) Z q u F N) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let W := J.fubini (innerCutLaw x)
  have hp := w.source.split (Ideal.finiteSet_isProper.pushforward e) (fun _ h' => h')
  have hz : W.Eventually (· ∈ Z) := J.eventually_mono hp.large hv.retain
  have hu : HeightDiverges (W.pushforward q) u := by
    unfold W
    rw [hp.project]
    exact hb.grow
  exact w.ceiling _ (vp.event_menu p (h₀.large i)
    (w.high h₀.aleph vp.proper (fun _ h' => h')) hz hu N)

theorem MenuEvent.actual
    (hv : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N))
    {l : Point δ} (hl : l ∈ menuSites V q t m) :
    l ∈ Z ∧ m ≤ u (q l) ∧
      (menuData k g (menuLow m l) = (g m l).cof ∧ δ < (g m l).cof ∧ (g m l).cof < k l) ∧
      FloorPass (k i) F (r m) (menuLow m l) ∧
      menuRaw (menuSlot a m) l ∉ MenuHats (k i) F N := by
  have ht := hv.test l hl.1 hl.2.1
  exact ⟨ht.1,hl.2.2.trans ht.2.1,ht.2.2 m hl.2.2⟩

theorem SharedCutWitness.menu_column
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (p₀ : MenuAtlas k i g F) (h₀ : CutRowData k μ G C)
    (vp : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) r g)
    (hv : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N)) (m : ℕ) :
    OnSupport (menuData k g) (menuPacket V q t m) (finStep (k i) (r m+1)) := by
  apply (onSupport_image_local (menuLow m) p₀.matrix.regular (menuSites V q t m)
    (fun l _ => (mk_set_le _).trans_lt (p₀.size (menuLow m l)))).mpr
  obtain ⟨D,hD,he⟩ := exists_ultrafilterDual_ideal_extending _ vp.proper
  have hr := (p₀.matrix.system.readout_iff p₀.matrix.regular p₀.matrix.prog
    p₀.size vp.proper (menuLow m)).mp (vp.column p₀ (h₀.large i) m)
  exact ⟨D,hD,fun hh => (hD.small_iff_not_eventually _).mp hh (he _ (w.menu_sites hv m)),
    (p₀.matrix.system.readout_iff p₀.matrix.regular p₀.matrix.prog p₀.size hD.1
      (menuLow m)).mpr ⟨he _ hr.1,fun _ h => he _ (hr.2 _ h)⟩⟩

structure WholeMenu (k : Point δ → Cardinal.{u}) (i : Point δ) (a : ℕ)
    (g : ℕ → Point δ → Ordinal.{u}) (r : ℕ → ℕ)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (Y Z : Set (Point δ)) (u : Point δ → ℕ) (V : Set (Point δ)) (t : Point δ → ℕ)
    (F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))) (N : ℕ) : Prop where
  atlas : MenuAtlas k i g F
  cover : CoversFloor (k i) F N
  budget : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N)
  signed : FloorMenu (k i) (menuData k g) F r (menuPacket V q t)
  below : ∀ l ∈ Y, k l < k i

theorem SharedCutWitness.menu_realize
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (p₀ : MenuAtlas k i g F) (h₀ : CutRowData k μ G C)
    (vp : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) r g)
    (hv : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N))
    (hn : CoversFloor (k i) F N) :
    WholeMenu k i a g r e x q Y Z u V t F N := by
  refine ⟨p₀,hn,hv,⟨?_,w.menu_column p₀ h₀ vp hv⟩,fun _ hl => h₀.strict (w.below _ hl)⟩
  rintro m _ ⟨l,hl,rfl⟩
  exact (MenuEvent.actual hv hl).2.2.2.1

theorem WholeMenu.real
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    {l : Point δ} (hl : l ∈ menuSites V q t m) :
    l ∈ Z ∧ m ≤ u (q l) ∧ menuData k g (menuLow m l) = (g m l).cof ∧
      δ < (g m l).cof ∧ (g m l).cof < k l ∧ k l < k i := by
  obtain ⟨hz,hu,⟨he,h₁,h₂⟩,_⟩ := MenuEvent.actual w.budget hl
  exact ⟨hz,hu,he,h₁,h₂,w.below _ (w.budget.sub hl.1)⟩

theorem WholeMenu.raw_gap
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hχ : k i < τ) (hτ : τ ≤ Order.succ (omegaStep (k i))) :
    ¬OnSupport (menuData k g) (menuOriginals V q t a) τ := by
  refine w.atlas.matrix.gap w.cover ?_ hχ hτ
  intro y hy
  obtain ⟨m,l,hl,rfl⟩ := mem_iUnion.mp hy
  exact (MenuEvent.actual w.budget hl).2.2.2.2

theorem WholeMenu.profiles
    (w : WholeMenu k i a g r e x q Y Z u V t F N) (M : Set ℕ) (hχ : k i < τ) :
    OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ ↔
      (∃ m ∈ M, τ = finStep (k i) (r m+1)) ∨
      (τ = Order.succ (omegaStep (k i)) ∧ ∀ n, ∃ m ∈ M, n < r m) :=
  w.signed.spectrum w.atlas.matrix M hχ

theorem WholeMenu.global_disjoint
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hχ : k i < τ) (ht : OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ) :
    ¬OnSupport (menuData k g) (menuOriginals V q t a) τ :=
  w.raw_gap hχ (w.atlas.matrix.cover_bound (w.signed.sub w.cover) ht)

theorem WholeMenu.unbounded
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hm : ∀ n, ∃ m ∈ M, n < r m) :
    OnSupport (menuData k g) (menuSupport (menuPacket V q t) M)
      (Order.succ (omegaStep (k i))) :=
  (w.signed.max_iff w.atlas.matrix).mpr hm

/-- Choose the cuts on the prescribed scales first, then rebuild the joint
carrier. The whole-menu conclusions have no tail-law restriction. They
only concern entries within the one common growing budget. -/
theorem SharedCutWitness.whole_menu
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h₀ : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g Z H η u V t F N, (∀ m, (d m).Hit i q (g m)) ∧
      ProfileRectangle k i Y Z e x q H (fun m => (d m).rank) g ∧
      OwnerBands i d g η Z q H u ∧
      WholeMenu k i a g (fun m => (d m).rank) e x q Y Z u V t F N := by
  obtain ⟨g,Z,H,η,u,hg,hz,hu⟩ := w.owner_spectra h₀ hi d
  have vp := w.profiles d hg
  obtain ⟨F,p₀⟩ := h₀.menu_atlas hi g
  obtain ⟨N,hN⟩ := p₀.matrix.cover
  obtain ⟨V,t,hv⟩ := w.menu_budget p₀ h₀ hz hu vp N
  exact ⟨g,Z,H,η,u,V,t,F,N,hg,hz,hu,w.menu_realize p₀ h₀ vp hv hN⟩

end MenuColumn

end InfinitaryCombinatorics.PCF
