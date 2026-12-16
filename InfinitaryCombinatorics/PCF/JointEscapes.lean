import InfinitaryCombinatorics.PCF.JointWidths

/-!
# Escaping joint laws read the original terminal value over the owners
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
  {V' : Ideal (Point δ × ℕ)}

theorem LowCutAssembly.joint_escape (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst))
    (hg : ∀ M : Point δ → ℕ, P.Eventually fun p => M (q p.1) < p.2) :
    HasTrueCofinality (frame (horizontalRow k 0)
      (P.pushforward fun p => q p.1)) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  let D (j) := escapeGate (stationCylinder (innerCutLaw x j)) Prod.snd univ
  have w := (z.split hk he).cylinder
  have hz : P.Eventually (univ : Set (Point δ × ℕ)) :=
    P.eventually_of_forall fun _ => trivial
  have hle := split_cylinder_le hl
  have w' := w.escape_split (g := Prod.snd) hp hle hz hg
  have hl' := w.escape_le (g := Prod.snd) hle hz hg
  have ha (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hr.aleph (j,0)
  have hb (p) := (z.joint_bounds p).1
  apply w'.extension_iff hp hl' ha hb
  intro j hj
  have hc : (D j).Eventually fun p => q p.1 = j := w'.cells j hj
  have hd : HeightDiverges (D j) Prod.snd := escapeGate_diverges _ _ _
  have hd' : HeightDiverges (D j) (fun p => p.2 - 1) := by
    intro n
    exact (D j).eventually_mono (hd (n+1)) fun p h' => by
      change n+1 < p.2 at h'
      change n < p.2 - 1
      omega
  have hl'' : (innerCutLaw x j).Le ((D j).pushforward Prod.fst) :=
    stationCylinder_push (escapeGate_le _ _ _)
  have ht := (z.layers j hj.1).mixed_read hr hr.pair_size hj.2 hl'' hd'
  refine tcf_of_eventual_eq (fun p =>
    (z.layers j hj.1).clip_rows.regular (p.2 - 1) p.1) hb hj.2 (ha j) ?_ ht
  apply (D j).eventually_mono ((D j).eventually_and hc (hd 0))
  rintro ⟨l,r⟩ ⟨hc',hr'⟩
  change q l = j at hc'
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr').elim
  | succ n =>
    simp only [jointLow,hc',cutProfile,Nat.succ_sub_one]

end InfinitaryCombinatorics.PCF
