import Formalizations.CHBracket.PrefixOrder

/-!
# Detecting extension from regular open cones

If the support and the domain of the collapse have already been
enlarged, cone inclusion is actual extension. Indeed the addresses
admitting a correct lift form a closed projection of a compact set.
Every neighbourhood meets it by the finite face argument.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

theorem cone_resume (p : Plan D s) : cone (p.cut ⊤) = (system D).incl le_top (cone p) := by
  refine le_antisymm (((system D).below_iff le_top).mpr (cone_mono (resume_cut p).le))
    (order_on_cones fun q h => cone_le_of_dense fun r le => ?_)
  have l : cone (r.cut s) ≤ cone p :=
    ((system D).below_iff le_top).mp ((cone_mono le).trans h)
  obtain ⟨u,ur,up⟩ := cone_compat.mp (by rw [inf_eq_left.mpr l]; exact cone_pos _)
  exact ⟨splice ur le_top,splice_le ur le_top,
    cone_mono (le_resume.mpr ((cut_splice ur le_top).le.trans up))⟩

theorem cone_at {p q : Plan D t} (h : cone q ≤ cone p) (l : s ≤ t) :
    cone (q.cut s) ≤ cone (p.cut s) := by
  apply ((system D).below_iff l).mp
  exact h.trans (((system D).below_iff l).mpr le_rfl)

def fitsGraph (p q : Full D) : Set (A Λ × A Λ) :=
  {z | p.f z.2 = q.f z.1 ∧ ∀ i ν, (i,ν) ∈ p.dom → p.pay i ν z.2 = q.pay i ν z.1}

theorem graph_closed (p q : Full D) : IsClosed (fitsGraph p q) := by
  unfold fitsGraph
  rw [ofPred_and]
  refine (isClosed_eq (p.chart.cont.comp continuous_snd)
    (q.chart.cont.comp continuous_fst)).inter ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun ν => isClosed_iInter fun _ => ?_
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [(continuous_snd.tendsto z).eventually (p.flat i ν _),
    (continuous_fst.tendsto z).eventually (q.flat i ν _)] with y a b
  exact fun e => hz (a.symm.trans (e.trans b))

theorem geometric_full (h : cone q ≤ cone p) (supp : p.supp ⊆ q.supp) (dom : p.dom ⊆ q.dom) :
    q ≤ p := by
  refine ⟨supp,dom,fun x => ?_⟩
  have cl := ((graph_closed p q).isCompact.image continuous_fst).isClosed
  have dense : x ∈ closure (Prod.fst '' fitsGraph p q) := by
    refine mem_closure_iff_nhds.mpr fun w hw => ?_
    have k : w ∈ 𝓝 (pull (le_refl q) x) := by rw [pull_id]; exact hw
    obtain ⟨t,l,_,ok⟩ := subbox (le_refl q) k ∅
    have e := (cone_mono l).trans h
    obtain ⟨r,rt,rp⟩ := cone_compat.mp (by rw [inf_eq_left.mpr e]; exact cone_pos _)
    have rq := rt.trans l
    let y : A Λ := default
    have mem : pull rq y ∈ w := by
      rw [pull_comp rt l]
      exact ok _
    refine ⟨pull rq y,mem,⟨pull rq y,pull rp y⟩,⟨?_,?_⟩,rfl⟩
    · exact (apply_pull rp _).trans (apply_pull rq _).symm
    · exact fun i ν a => (pay_pull rp _ i ν a).trans (pay_pull rq _ i ν (dom a)).symm
  rw [cl.closure_eq] at dense
  obtain ⟨⟨_,y⟩,e,rfl⟩ := dense
  exact ⟨y,e⟩

theorem geometric {p q : Plan D s} (h : cone q ≤ cone p) (supp : p.supp ⊆ q.supp)
    (dom : p.dom ⊆ q.dom) : q ≤ p := by
  have l : cone (q.cut ⊤) ≤ cone (p.cut ⊤) := by
    rw [cone_resume,cone_resume]
    exact OrderHomClass.mono _ h
  have u := cut_mono (geometric_full l (fun _ e => ⟨supp e.1,e.2⟩)
    (fun _ e => ⟨dom e.1,e.2⟩)) s
  rwa [resume_cut,resume_cut] at u

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
