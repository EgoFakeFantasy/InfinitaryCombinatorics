import InfinitaryCombinatorics.PCF.RaisedCutTable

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
