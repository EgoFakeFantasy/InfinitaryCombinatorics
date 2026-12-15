import InfinitaryCombinatorics.MAD.PlusTrace

/-!
# A fresh path through nested charts

Guzmán, *There is a ⁺-Ramsey MAD family*, proof of Theorem 23, Claim 24
and the final binary construction. Distinct cuts read an externally chosen binary stream. Labels
from earlier stages read at most one stream each. Only finitely many
earlier ideal payments are needed for any proposed cover of the
resulting real.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
open Set Cardinal Invariants WeakTower Forcing.MadMiller

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}
  {p : Chart} {T : Set (List ℕ)}

/-- Keep every finite ideal payment while fusing to a single full branch. -/
theorem positive_path (st : Stage D M) (hx : TreeSplitting (range X))
    (sd : R0.splittingNumber ≤ dominatingNumber)
    (rise : p.Rising) (thin : ∀ a ∈ family D M, Thin p a) :
    ∃ y, Through p y ∧ ¬ InIdeal (family D M) (range y) := by
  classical
  let Y := {r : Chart // Rising r ∧ ∀ a ∈ family D M, Thin r a}
  choose w cut using fun q : Y => has_cut hx q.val
  have pick (q : Y) (v : Bool) : ∃ r : Y, Refines r.val q.val ∧
      (q.val.node []).length < (r.val.node []).length ∧
      Uniform r.val (side (X (w q).stop) v) ∧
      ∀ y, Through r.val y → ¬ InIdeal (tests D M (w q)) (range y) := by
    obtain ⟨u,lu,gu,hu,uok⟩ := (cut q).child st sd q.property.1 q.property.2 v
    exact ⟨⟨u,lu.rising q.property.1,fun a ha => lu.thin (q.property.2 _ ha)⟩,lu,gu,hu,uok⟩
  choose step le grow uni kept using pick
  let Q (f : ℕ → Bool) : ℕ → Y :=
    Nat.rec ⟨p,rise,thin⟩ (fun n q => step q (f n))
  let readBy (l : Word) (f : ℕ → Bool) :=
    ∀ n, (w (Q f n)).stop < l.stop ∧ l.bit (w (Q f n)).stop = f n
  have one (l f g) (h : readBy l f) (k : readBy l g) : f = g := by
    have agree (n) (he : Q f n = Q g n) : f n = g n :=
      (h n).2.symm.trans ((congrArg (fun q => l.bit (w q).stop) he).trans (k n).2)
    funext n
    apply agree
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (Q f n) (f n) = step (Q g n) (g n)
      rw [agree n ih,ih]
  have free : ∃ f, ∀ l ∈ WeakTower.labels M, ¬ readBy l f := by
    by_contra! hn
    choose l hm h using hn
    have inj : Function.Injective (fun f => (⟨l f,hm f⟩ : WeakTower.labels M)) := by
      intro f g e
      have he : l f = l g := congrArg Subtype.val e
      exact one _ f g (h f) (he.symm ▸ h g)
    apply (labels_lt st.size).not_ge
    simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective inj
  obtain ⟨f,hf⟩ := free
  let P (n) := (Q f n).val
  let W (n) := w (Q f n)
  have ord (n) : Refines (P (n+1)) (P n) := le (Q f n) (f n)
  have longer (n) : ((P n).node []).length < ((P (n+1)).node []).length :=
    grow (Q f n) (f n)
  have hc (n) : Cut X (P n) (W n) := cut _
  have mark (n) : (W n).stop < (W (n+1)).stop ∧ (W (n+1)).bit (W n).stop = f n :=
    (hc n).next_bit (hc (n+1)) (ord n) (uni _ _)
  have diff (l) (hl : l ∈ WeakTower.labels M) :
      ∃ n, ¬ Compatible l (W n) ∨ l.stop < (W n).stop := by
    by_contra! hn
    apply hf l hl
    intro n
    have h := (mark n).1.trans_le (hn (n+1)).2
    exact ⟨h,((hn (n+1)).1 _ h (mark n).1).trans (mark n).2⟩
  have mono : Monotone (fun n => tests D M (W n)) :=
    monotone_nat_of_le_succ fun n =>
      tests_mono ((hc n).compatible (hc (n+1)) (ord n)) (mark n).1.le
  obtain ⟨y,hy⟩ := fusion P ord longer
  refine ⟨y,hy 0,fun hs => ?_⟩
  obtain ⟨n,hn⟩ := lift_to_finite_stage mono (pay_all W diff) hs
  exact kept (Q f n) (f n) y (hy (n+1)) hn

theorem positive_branch (st : Stage D M) (hx : TreeSplitting (range X))
    (hy : PositiveSplitters (range X)) (sd : R0.splittingNumber ≤ dominatingNumber)
    (sa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (hT : PositiveBranching (family D M) T) :
    ∃ y, (∀ n, path y n ∈ T) ∧ ¬ InIdeal (family D M) (range y) := by
  obtain ⟨q,hq,rq,tq⟩ := on_rows hT (fun s hs => by
    obtain ⟨a,ha,hi,ho,_⟩ := tagged_escape st hy sa hs
    exact ⟨a,ha,hi,ho⟩)
  obtain ⟨y,h,ok⟩ := positive_path st hx sd rq tq
  exact ⟨y,h.branch hq hT.2.1,ok⟩

end InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
