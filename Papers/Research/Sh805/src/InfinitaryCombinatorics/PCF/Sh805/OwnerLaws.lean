import InfinitaryCombinatorics.PCF.Sh805.ProfileRectangles

/-!
# Owner-supported spectra and changes of law

Keep the owner map and the actual packet of leaves in the spectrum test.
An arbitrary law on leaves is not assumed to split.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section GapRectangle

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- Convert an actual Fréchet test, not a statement about an unspecified
ultrafilter, into an explicit tail estimate. -/
theorem ladder_test_tail {P : Point δ → Prop}
    (h : ((Ideal.finiteSet ℕ).pushforward e).Eventually P) :
    ∃ b, ∀ x ≥ b, P (e x) := by
  have hf : Set.Finite {x | ¬ P (e x)} := h
  obtain ⟨b,hb⟩ := hf.bddAbove
  exact ⟨b+1,fun x hx => Classical.byContradiction fun hx' =>
    (not_le_of_gt hx) (hb (show x ∈ {y | ¬ P (e y)} from hx'))⟩

end GapRectangle

section SlopeIdeal

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

theorem slope_tail {P : Point δ → Prop}
    (hp : ∃ b, ∀ m ≥ b, P (e m)) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually P := by
  obtain ⟨b,hb⟩ := hp
  apply (Ideal.finiteSet_small_iff _).mpr
  exact (finite_lt_nat b).subset fun x hx => lt_of_not_ge fun h => hx (hb x h)

end SlopeIdeal

section LowCutCeiling

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- On a Fréchet ladder, countably many eventual tests hold in a
single lower band. The cap is chosen before every later extension
ideal and every (possibly nonmonotone) height selector. -/
theorem ladder_screen_ceiling (he : Function.Injective e)
    {P : ℕ → Point δ → Prop} (hp : ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually (P r)) :
    ∃ H, HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) H ∧
      ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ∀ r ≤ H j, P r j := by
  classical
  choose d hd using fun r => ladder_test_tail (hp r)
  let D (n : ℕ) := (Finset.range (n+1)).sup d
  let g (m : ℕ) := Nat.findGreatest (fun n => D n ≤ m) m
  let H := g ∘ Function.invFun e
  have hH (m) : H (e m) = g m := by simp only [H,Function.comp,Function.leftInverse_invFun he m]
  refine ⟨H,fun n => slope_tail ⟨max (n+1) (D (n+1)),?_⟩,slope_tail ⟨D 0,?_⟩⟩
  · intro m hm
    rw [hH]
    exact Nat.le_findGreatest (le_of_max_le_left hm) (le_of_max_le_right hm)
  intro m hm r hr
  rw [hH] at hr
  have hh : D (g m) ≤ m := Nat.findGreatest_spec (P := fun n => D n ≤ m) (Nat.zero_le m) hm
  exact hd r m ((Finset.le_sup (f := d) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans hh)

end LowCutCeiling

section SplitLaw

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

theorem SplitLaw.project (w : SplitLaw J D E π) : (J.fubini D).pushforward π = J := by
  apply Ideal.ext
  intro A
  constructor
  · intro h
    apply J.subset_small (J.eventually_and w.large
      (show J.Eventually fun i => (D i).Small (fun x => A (π x)) from h))
    intro i hi hh
    apply w.inner i hh.1
    exact (D i).subset_small ((D i).union_small hh.2 (w.cells i hh.1))
      fun x _ => or_iff_not_imp_right.mpr fun h' => (not_not.mp h').symm ▸ hi
  intro h
  apply J.eventually_mono (J.eventually_and w.large
    (show J.Eventually fun i => ¬ A i from J.subset_small h fun _ hx => not_not.mp hx))
  exact fun i hi => (D i).subset_small (w.cells i hi.1) fun x hx he => hi.2 (he ▸ hx)

end SplitLaw

section OwnerSpectrum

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

def ownerPacket (Z : Set (Point δ)) (q : Point δ → Point δ) (j : Point δ) : Set (Point δ) :=
  {l ∈ Z | q l = j}

/-- All labels on the cell, including principal ultrafilter values.
No specific choice of the original inner law is imposed. -/
def ownerSpectrum (Z : Set (Point δ)) (q : Point δ → Point δ)
    (y : Point δ → Cardinal.{u}) (j : Point δ) : Set Cardinal.{u} :=
  {τ | OnSupport y (ownerPacket Z q j) τ}

theorem ownerSpectrum.regular (hy : ∀ l, (y l).IsRegular)
    (hz : τ ∈ ownerSpectrum Z q y j) : τ.IsRegular := by
  obtain ⟨U,hu,_,ht⟩ := hz
  exact true_length_regular hy hu.1 ht

theorem ownerSpectrum.realize (hz : τ ∈ ownerSpectrum Z q y j) :
    ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧ U.Eventually (· ∈ ownerPacket Z q j) ∧
      HasTrueCofinality (frame y U) (length τ) := by
  obtain ⟨U,hu,hs,ht⟩ := hz
  exact ⟨U,hu,Classical.byContradiction fun h => hs ((hu.small_iff_not_eventually _).mpr h),ht⟩

theorem ownerSpectrum.leaf (hy : ∀ l, (y l).IsRegular)
    (hz : j ∈ Z) : y j ∈ ownerSpectrum Z q y (q j) := by
  have he : (Ideal.excludePoint j).Eventually (· ∈ ownerPacket Z q (q j)) :=
    (Ideal.excludePoint_eventually_iff _ _).mpr ⟨hz,rfl⟩
  exact ⟨_,Ideal.excludePoint_isUltrafilterDual j,
    fun hh => ((Ideal.excludePoint_isUltrafilterDual j).small_iff_not_eventually _).mp hh he,
    principal_tcf _ hy _⟩

theorem ownerSpectrum.congr (hy : ∀ l, (y l).IsRegular) (hy' : ∀ l, (y' l).IsRegular)
    (he : ∀ l, q l = j → y l = y' l) (hz : τ ∈ ownerSpectrum Z q y j) :
    τ ∈ ownerSpectrum Z q y' j := by
  obtain ⟨U,hu,hs,ht⟩ := ownerSpectrum.realize hz
  exact ⟨U,hu,fun hh => (hu.small_iff_not_eventually _).mp hh hs,
    tcf_of_eventual_eq hy hy' hu.1 (true_length_regular hy hu.1 ht)
      (U.eventually_mono hs fun l hl => he l hl.2) ht⟩

/-- Select the witnessing inner laws. This constructs a sum; it says
nothing about disintegrating an externally specified ultrafilter. -/
theorem ownerSpectrum.sum (hy : ∀ l, (y l).IsRegular) (hp : ∀ j, (p j).IsRegular)
    (hJ : J.IsProper) (ht : J.Eventually fun j => p j ∈ ownerSpectrum Z q y j) :
    ∃ D : Point δ → Ideal (Point δ), (∀ j, (D j).IsUltrafilterDual) ∧
      SplitLaw J D {j | p j ∈ ownerSpectrum Z q y j} q ∧ (J.fubini D).Eventually (· ∈ Z) ∧
      ∀ τ : Cardinal.{u}, HasTrueCofinality (frame p J) (length τ) ↔
        HasTrueCofinality (frame y (J.fubini D)) (length τ) := by
  let M := {j | p j ∈ ownerSpectrum Z q y j}
  have hh (j : Point δ) : ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧
      (j ∈ M → U.Eventually (· ∈ ownerPacket Z q j) ∧
        HasTrueCofinality (frame y U) (length (p j))) := by
    by_cases hj : j ∈ M
    · obtain ⟨U,hu,hs,hu'⟩ := ownerSpectrum.realize (show p j ∈ ownerSpectrum Z q y j from hj)
      exact ⟨U,hu,fun _ => ⟨hs,hu'⟩⟩
    exact ⟨_,Ideal.excludePoint_isUltrafilterDual j,fun h => (hj h).elim⟩
  choose D hD using hh
  have hw : SplitLaw J D M q := ⟨hJ,ht,fun j _ => (hD j).1.1,
    fun j hj => (D j).eventually_mono ((hD j).2 hj).1 fun _ hl => hl.2⟩
  obtain ⟨Φ,hΦ⟩ := hw.order hp hy fun j hj => ((hD j).2 hj).2
  exact ⟨D,fun j => (hD j).1,hw,J.eventually_mono ht (fun j hj =>
    (D j).eventually_mono ((hD j).2 hj).1 fun _ hl => hl.1),
    fun _ => hΦ.tcf hJ hw.proper_flat hp hy⟩

theorem SharedCutWitness.cell_tail (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hy : Z ⊆ Y) (hz : U.Eventually (· ∈ Z))
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (U.pushforward q)) :
    ∀ j < i, U.Eventually fun l => j < l := by
  intro j hj
  have hs : ∃ s, j < e s := by
    by_contra! hn
    have hE : (Ideal.finiteSet ℕ).Eventually fun s => j < e s := w.source.cofinal j hj
    exact Ideal.finiteSet_isProper.not_eventually_of_forall_not (fun s h' => (hn s).not_gt h') hE
  obtain ⟨s,hs⟩ := hs
  have hq : U.Eventually fun l => e s < q l := he _ (w.source.cofinal _ (w.source.outer s).2)
  apply U.eventually_mono (U.eventually_and hz hq)
  intro l hl
  obtain ⟨n,_,_,hn,_,ha,_⟩ := w.trimmed.leaves l (hy hl.1)
  exact hs.trans (ha s (w.source.increasing.lt_iff_lt.mp (hl.2.trans_eq hn)))

theorem SharedCutWitness.owner_growth (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) :
    HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) h := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hw := w.source.split (Ideal.finiteSet_isProper.pushforward e) (fun _ h' => h')
  have hz : (K.fubini (innerCutLaw x)).Eventually (· ∈ Z) := K.eventually_mono hw.large v.retain
  have hf := w.cell_tail v.sub hz (fun _ h' => by rw [hw.project]; exact h')
  intro n
  obtain ⟨j,hj,hh⟩ := v.grow n
  rw [← hw.project]
  exact (K.fubini _).eventually_mono ((K.fubini _).eventually_and hz (hf j hj))
    fun _ h' => hh _ h'.1 h'.2

theorem SharedCutWitness.select_spectra (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (hp : ∀ j, (p j).IsRegular) (ht : J.Eventually fun j => t j ≤ h j)
    (hv : J.Eventually fun j => p j ∈ ownerSpectrum Z q (endpointCofs (g (t j))) j) :
    HasTrueCofinality (frame p J) (length τ) ↔ FloorReading (k i) J (r ∘ t) τ := by
  let y (l : Point δ) := endpointCofs (g (t (q l))) l
  have hy (l) : (y l).IsRegular := endpointCofs_regular _ _
  have ha : J.Eventually fun j => p j ∈ ownerSpectrum Z q y j := by
    refine J.eventually_mono hv fun j h' =>
      ownerSpectrum.congr (endpointCofs_regular _) hy ?_ h'
    intro l hl
    simp only [y,hl]
  obtain ⟨D,_,hw,hz,ho⟩ := ownerSpectrum.sum hy hp hj ha
  have he' : ((Ideal.finiteSet ℕ).pushforward e).Le ((J.fubini D).pushforward q) := by
    rw [hw.project]
    exact he
  have hf := w.cell_tail v.sub hz he'
  have ht' : (J.fubini D).Eventually fun l => t (q l) ≤ h (q l) := by
    change ((J.fubini D).pushforward q).Eventually fun j => t j ≤ h j
    rw [hw.project]
    exact ht
  have hx := v.read (show #(Point δ) ≤ δ from (mk_ord_toType _).le)
    (J.fubini D) hw.proper_flat id (t ∘ q) hz hf ht'
  have hu : FloorReading (k i) (J.fubini D) (r ∘ (t ∘ q)) τ ↔
      FloorReading (k i) J (r ∘ t) τ := by
    change FloorReading (k i) ((J.fubini D).pushforward q) (r ∘ t) τ ↔ _
    rw [hw.project]
  exact (ho τ).trans ((hx.classify τ).trans hu)

end OwnerSpectrum

end InfinitaryCombinatorics.PCF
