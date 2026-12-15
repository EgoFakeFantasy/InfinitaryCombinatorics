import InfinitaryCombinatorics.PCF.Boxes
import InfinitaryCombinatorics.PCF.GammaBounds

/-! Shelah's revised GCH. We prove a uniform bound on the number of
pieces, including at singular exponents, by induction on the base. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ κ ρ L : Cardinal.{u}} {g : Section a}

theorem diverse_of_tcf {τ : Cardinal.{u}} (hr : ∀ i, (a i).IsRegular)
    (ht : HasTrueCofinality (frame a J) (length τ)) (hτ : τ.IsRegular)
    (hl : #X < τ) : ∃ g, ∃ d : X → Section a, Diverse J g d := by
  obtain ⟨v⟩ := strict_scale_of_tcf hr ht hτ
  have inc (x y : Point τ) (h : x < y) : ModLT J (a := a) (v.seq x) (v.seq y) :=
    J.eventually_mono (v.increasing h) (fun _ he => lt_of_not_ge he.2)
  obtain ⟨e⟩ := (show Nonempty (X ↪ Point τ) from hl.le.trans_eq (mk_ord_toType _).symm)
  obtain ⟨z,hz⟩ := strict_bound hτ hl e
  refine ⟨v.seq z,fun x => v.seq (e x),fun x => inc _ _ (hz x),fun x y h => ?_⟩
  rcases (e.injective.ne h).lt_or_gt with h' | h'
  · exact J.subset_small (inc _ _ h') fun _ he hlt => hlt.ne he
  · exact J.subset_small (inc _ _ h') fun _ he hlt => hlt.ne he.symm

def UniformCovers (μ : Cardinal.{u}) (X : Type u) :=
  ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ → κ < μ → CoverBound X κ κ σ #X

private theorem small_covers (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hx : #X < μ) :
    UniformCovers μ X := by
  let σ := Order.succ (max ℵ₀ #X)
  have hσ : ℵ₀ < σ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  refine ⟨σ,hm.isSuccLimit.succ_lt (max_lt hu hx),hσ,fun κ hk _ => ?_⟩
  cases isEmpty_or_nonempty X with
  | inl he =>
    exact ⟨∅,by simp,by simp,fun _ _ => ⟨∅,Subset.rfl,by simpa using aleph0_pos.trans hσ,
      fun x => isEmptyElim x⟩⟩
  | inr he =>
    refine ⟨{Set.univ},by simpa using (Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr he)),?_,fun S _ =>
      ⟨{Set.univ},Subset.rfl,by simpa using one_lt_aleph0.trans hσ,by simp⟩⟩
    intro C hC
    obtain rfl := mem_singleton_iff.mp hC
    rw [mk_univ]
    exact (le_max_right _ _).trans ((Order.le_succ _).trans hk)

private theorem covers_of_large_rep {ν θ τ : Cardinal.{u}}
    (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ #X)
    (ih : ∀ Y : Type u, #Y < #X → UniformCovers μ Y)
    (hs : ℵ₀ < σ) (hcof : μ.ord.cof < σ ∨ μ.ord.cof = μ)
    (hθ : θ < μ) (hv : ν ≤ #X) (hr : GammaRep ν θ σ τ) (hτ : #X < τ) :
    UniformCovers μ X := by
  classical
  obtain ⟨ht,I,a,J,hI,_,ha,hv',hj,hc,_,htcf⟩ := hr
  have hi := hI.trans_lt hθ
  obtain ⟨g,hg,d,hd⟩ := minimal_diverse hm hu hi hl (modLT_wf hj hc hs)
    (diverse_of_tcf ha htcf ht hτ)
  choose t ht using fun i => ih (Iio (g i)) ((initial_small _).trans ((hv' i).trans_le hv))
  obtain ⟨ρ,hρ,hs'⟩ := uniform_sparse hu hi hc hcof hg t (fun i => (ht i).1)
  let T := {i | t i ≤ ρ}
  let K := J.localize (· ∈ T)
  have hK : K.Eventually (· ∈ T) := J.subset_small J.empty_small (fun _ h => (h.1 h.2).elim)
  have hd' : Diverse K g d :=
    ⟨fun x => J.le_localize (· ∈ T) _ (hd.1 x),fun x y h => J.le_localize (· ∈ T) _ (hd.2 x y h)⟩
  let b := max ℵ₀ (max ((ρ + 1) ^ #I) (2 ^ #I))
  have hb : b < μ := max_lt hu (max_lt (power_lt_limit hm
    (add_one_lt_of_lt hm.aleph0_le hρ) hi) (hm.isStrongPrelimit hi))
  let δ := Order.succ (max ρ b)
  have hδ : b < δ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  refine ⟨δ,hm.isSuccLimit.succ_lt (max_lt hρ hb),(le_max_left _ _).trans_lt hδ,
    fun κ hk hk' => ?_⟩
  have hc' := box_cover hm hi hl (((le_max_left _ _).trans hδ.le).trans hk) hδ hs' hd' T hK
    (fun i h => ⟨t i,h,(ht i).2.2 κ ((show t i ≤ ρ from h).trans ((le_max_left _ _).trans
      ((Order.le_succ _).trans hk))) hk'⟩)
  obtain ⟨P,hp,hp',H⟩ := hc'.trim hm hl (power_lt_limit hm hk' hi)
  refine ⟨P,hp,hp',fun S hS => ?_⟩
  obtain ⟨F,hf,hf',he⟩ := H S hS
  exact ⟨F,hf,hf',he.ge⟩

theorem uniform_covers (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (X : Type u) :
    UniformCovers μ X := by
  classical
  suffices ∀ L : Cardinal.{u}, ∀ Y : Type u, #Y = L → UniformCovers μ Y from this _ X rfl
  intro L
  refine Cardinal.lt_wf.induction (motive := fun L => ∀ Y : Type u, #Y = L → UniformCovers μ Y) L ?_
  rintro _ ih Y rfl
  rcases lt_or_ge #Y μ with hx | hx
  · exact small_covers hm hu hx
  have start : ∃ σ < μ, σ.IsRegular ∧ ℵ₀ < σ ∧ (μ.ord.cof < σ ∨ μ.ord.cof = μ) := by
    rcases (Ordinal.cof_ord_le μ).eq_or_lt with h | h
    · exact ⟨_,hm.isSuccLimit.succ_lt hu,isRegular_succ le_rfl,Order.lt_succ _,Or.inr h⟩
    · exact ⟨_,hm.isSuccLimit.succ_lt (max_lt hu h),isRegular_succ (le_max_left _ _),
        (le_max_left _ _).trans_lt (Order.lt_succ _),
        Or.inl ((le_max_right _ _).trans_lt (Order.lt_succ _))⟩
  obtain ⟨σ,hσ,hs,hs',hcof⟩ := start
  by_cases h : ∀ κ, σ ≤ κ → κ < μ → ∀ ν, κ < ν → ν ≤ #Y →
      ∀ τ, GammaRep ν κ σ τ → τ ≤ #Y
  · exact ⟨σ,hσ,hs',fun κ hk hk' => cover_of_gamma (hs.aleph0_le.trans hk) le_rfl
      (hk'.trans_le hx) hs hs' le_rfl (h κ hk hk')⟩
  push Not at h
  obtain ⟨κ,_,hk,ν,_,hv,τ,hr,ht⟩ := h
  exact covers_of_large_rep hm hu hx (fun Z hz => ih _ hz Z rfl) hs' hcof hk hv hr ht

end InfinitaryCombinatorics.PCF
