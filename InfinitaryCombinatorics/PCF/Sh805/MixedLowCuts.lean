import InfinitaryCombinatorics.PCF.Sh805.AllSlotReaders

/-!
# Preserving a signed test on a joint law without disintegration
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal I} {V : Ideal X}
  {Z : I → ℕ} {p : X → I} {h : X → ℕ}
  {τ : Cardinal.{u}} {a : I × ℕ → Cardinal.{u}}

/-- The conclusion is for the original V. The auxiliary graph may
depend on the one failing test; it need not support V. -/
theorem capped_mixed_test {T : I → ℕ → Prop}
    (hd : D.Le (V.pushforward p)) (hh : HeightDiverges V h)
    (ha : V.Eventually fun x => h x ≤ Z (p x))
    (hs : ∀ K : Ideal I, K.IsProper → D.Le K → ∀ g, HeightDiverges K g →
      (K.Eventually fun i => g i ≤ Z i) → K.Eventually fun i => T i (g i)) :
    V.Eventually fun x => T (p x) (h x) := by
  classical
  by_contra hb
  obtain ⟨U,hu,hv,hf⟩ :=
    (SetIdeal.positive_iff_ultra V {x | ¬ T (p x) (h x)}).mp hb
  let g (i : I) := Nat.findGreatest (fun r => ¬ T i r) (Z i)
  have aux : U.Eventually fun x => h x ≤ g (p x) ∧ ¬ T (p x) (g (p x)) := by
    apply U.eventually_mono (U.eventually_and
      (show U.Eventually fun x => h x ≤ Z (p x) from hv _ ha) hf)
    intro x hx
    exact ⟨Nat.le_findGreatest (P := fun r => ¬ T (p x) r) hx.1 hx.2,
      Nat.findGreatest_spec (P := fun r => ¬ T (p x) r) hx.1 hx.2⟩
  have hg : HeightDiverges (U.pushforward p) g := by
    intro m
    apply U.eventually_mono (U.eventually_and aux
      (show U.Eventually fun x => m < h x from hv _ (hh m)))
    exact fun _ hx => hx.2.trans_le hx.1.1
  have ht : U.Eventually fun x => T (p x) (g (p x)) :=
    hs _ (hu.1.pushforward p) (fun _ h' => hv _ (hd _ h')) g hg
      ((U.pushforward p).eventually_of_forall fun _ => Nat.findGreatest_le _)
  exact hu.1.not_eventually_false (U.eventually_mono (U.eventually_and aux ht)
    fun _ hx => hx.1.2 hx.2)

end InfinitaryCombinatorics.PCF

/-!
# Lifting a common true cofinality from capped sections to arbitrary joint laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal I} {V : Ideal X}
  {Z : I → ℕ} {p : X → I} {h : X → ℕ}
  {τ : Cardinal.{u}} {a : I × ℕ → Cardinal.{u}}

/-- Ordinary progressivity is checked separately at the table, source,
and target. The conclusion gives a true scale even when V is not ultra. -/
theorem mixed_capped_tcf (hr : ∀ z, (a z).IsRegular)
    (hp : ∀ z, #(I × ℕ) < a z) (hi : ∀ z, #I < a z) (hx : ∀ z, #X < a z)
    (hv : V.IsProper) (hd : D.Le (V.pushforward p)) (hh : HeightDiverges V h)
    (ha : V.Eventually fun x => h x ≤ Z (p x))
    (hs : ∀ K : Ideal I, K.IsProper → D.Le K → ∀ g, HeightDiverges K g →
      (K.Eventually fun i => g i ≤ Z i) →
        HasTrueCofinality (frame (fun i => a (i,g i)) K) (length τ)) :
    HasTrueCofinality (frame (fun x => a (p x,h x)) V) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  refine (hB.readout_iff hr hp hx hv (fun x => (p x,h x))).mpr ⟨?_,?_⟩
  · apply capped_mixed_test (T := fun i r => (i,r) ∈ B τ) hd hh ha
    intro K hk he g hg hb
    exact ((hB.readout_iff hr hp hi hk (fun i => (i,g i))).mp
      (hs K hk he g hg hb)).1
  intro ν hν
  apply capped_mixed_test (T := fun i r => (i,r) ∉ B ν) hd hh ha
  intro K hk he g hg hb
  exact ((hB.readout_iff hr hp hi hk (fun i => (i,g i))).mp
    (hs K hk he g hg hb)).2 ν hν

end InfinitaryCombinatorics.PCF

/-!
# A progressive copy of the low table away from small coordinates
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {X : Type u} {D : Ideal X} {p : X → Point δ} {w : X → ℕ}

/-- Unlike pointwise agreement modulo the inner ideal at each fixed height,
the last clause can be used on joint laws with varying height. -/
theorem LowCutLayer.raised_table (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) :
    ∃ b : Point δ × ℕ → Cardinal.{u}, (∀ z, (b z).IsRegular) ∧
      (∀ z, #(Point δ × ℕ) < b z) ∧ (∀ z, #(Point δ) < b z) ∧
      (∀ z, δ < b z) ∧ ∀ l m, k (e m) < y m l → b (l,m) = y m l := by
  let b (z : Point δ × ℕ) := max (Order.succ δ) (y z.2 z.1)
  have hb (z) : δ < b z := (Order.lt_succ δ).trans_le (le_max_left _ _)
  have hδ : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hδ]
    exact (mul_le_mul' le_rfl hr.uncountable.le).trans_eq (mul_eq_self hr.uncountable.le)
  refine ⟨b,?_,fun z => hp.trans_lt (hb z),fun z => hδ.trans_lt (hb z),hb,?_⟩
  · intro z
    dsimp [b]
    rcases le_total (Order.succ δ) (y z.2 z.1) with h'|h'
    · rw [max_eq_right h']
      exact s.rows.regular _ _
    rw [max_eq_left h']
    exact isRegular_succ hr.uncountable.le
  intro l m hm
  exact max_eq_right (Order.succ_le_of_lt ((hr.large _).trans hm))

end InfinitaryCombinatorics.PCF

/-!
# Genuine low EUB profiles on every capped mixed law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {X : Type u} {D : Ideal X} {p : X → Point δ} {w : X → ℕ}

theorem LowCutLayer.mixed_sweep (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) (hx : #X ≤ δ)
    (hd : D.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (D.pushforward p))
    (hw : HeightDiverges D w) (ha : D.Eventually fun z => w z ≤ A (p z)) :
    (D.Eventually fun z => k (e (w z)) < y (w z) (p z)) ∧
    HasTrueCofinality (frame (fun z => y (w z) (p z)) D) (length (horizontalRow k 0 i)) := by
  obtain ⟨b,hb,hp,hi,hδ,hb'⟩ := s.raised_table hr
  have hf : D.Eventually fun z => k (e (w z)) < y (w z) (p z) :=
    capped_mixed_test (T := fun l r => k (e r) < y r l) he hw ha
      fun _ hk hk' g hg hg' => (s.sweep.2 _ hk hk' g hg hg').1
  refine ⟨hf,?_⟩
  have hmix : HasTrueCofinality (frame (fun z => b (p z,w z)) D)
      (length (horizontalRow k 0 i)) := by
    apply mixed_capped_tcf hb hp hi (fun z => hx.trans_lt (hδ z)) hd he hw ha
    intro J hj hj' g hg hg'
    obtain ⟨hf',ht⟩ := s.sweep.2 J hj hj' g hg hg'
    have hreg (l) := s.rows.regular (g l) l
    exact tcf_of_eventual_eq hreg (fun l => hb (l,g l)) hj (true_length_regular hreg hj ht)
      (J.eventually_mono hf' fun _ hl => (hb' _ _ hl).symm) ht
  have hreg (z) := hb (p z,w z)
  exact tcf_of_eventual_eq hreg (fun z => s.rows.regular (w z) (p z)) hd
    (true_length_regular hreg hd hmix) (D.eventually_mono hf fun _ hz => hb' _ _ hz) hmix

end InfinitaryCombinatorics.PCF

/-!
# Normalized low cuts read the terminal value on every escaping joint law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {X : Type u} {D : Ideal X} {p : X → Point δ} {w : X → ℕ}

/-- The cap is used to choose representatives, not to restrict the law.
No selector or disintegration of D is assumed. -/
theorem LowCutLayer.mixed_read (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) (hx : #X ≤ δ)
    (hd : D.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (D.pushforward p))
    (hw : HeightDiverges D w) :
    HasTrueCofinality (frame (fun z => clipCut y A (w z) (p z)) D)
      (length (horizontalRow k 0 i)) := by
  have hh : HeightDiverges D (fun z => min (w z) (A (p z))) := by
    intro n
    exact D.eventually_mono (D.eventually_and (hw n)
      (show D.Eventually fun z => n < A (p z) from he _ (s.sweep.1 n)))
      fun _ hz => lt_min hz.1 hz.2
  exact (s.mixed_sweep hr hx hd he hh
    (D.eventually_of_forall fun _ => min_le_right _ _)).2

end InfinitaryCombinatorics.PCF
