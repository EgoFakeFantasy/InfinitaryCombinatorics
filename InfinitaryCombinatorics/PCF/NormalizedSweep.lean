import InfinitaryCombinatorics.PCF.CutReps

/-!
# Normalized representatives still form an authentic low layer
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

theorem LowCutLayer.normalized (p : LowCutLayer k S i R e y A) :
    LowCutLayer k S i R e (clipCut y A) A := by
  refine ⟨p.increasing,p.sites,p.finalSeg,p.clip_rows,⟨p.sweep.1,?_⟩,?_⟩
  · intro V hv hd g hg hl
    have hh := p.sweep.2 V hv hd g hg hl
    have he : V.Eventually fun l => y (g l) l = clipCut y A (g l) l :=
      V.eventually_mono hl fun l h' => congrArg (fun n => y n l) (min_eq_left h').symm
    have hr (l) := p.rows.regular (g l) l
    exact ⟨V.eventually_mono (V.eventually_and hh.1 he) fun _ h' => h'.1.trans_eq h'.2,
      tcf_of_eventual_eq hr (fun l => p.clip_rows.regular (g l) l) hv
        (true_length_regular hr hv hh.2) he hh.2⟩
  obtain ⟨n,ν,s,hs,hz⟩ := p.origin
  choose z f hf using hz
  have hn := normalized_cut_reps (fun r => (hf r).2.1) p.sweep.1
  refine ⟨n,ν,s,hs,fun r => ⟨z r,_,(hf r).1,hn.1 r,?_⟩⟩
  funext l
  exact congrFun (hf (min r (A l))).2.2 l

end InfinitaryCombinatorics.PCF
