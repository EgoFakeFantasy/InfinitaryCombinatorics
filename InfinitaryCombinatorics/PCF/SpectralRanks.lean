import InfinitaryCombinatorics.PCF.Singular
import InfinitaryCombinatorics.PCF.Progressive

/-!
# Diagonal bounds at nonaccumulating ranks

Combine one section per label modulo its own threshold. At a singular
limit, only the cofinality many intermediate bounds have to be combined.
The labels no larger than that cofinality are dealt with separately.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}

/-- Below each regular cardinal the strictly lower labels are bounded.
At successor cardinals this is automatic. -/
def SeparatedRanks (b : X → Cardinal.{u}) : Prop :=
  ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ x, b x < θ → b x ≤ ρ

private theorem ranked_bound_to (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, (b x).IsRegular)
    (inj : Function.Injective b) (sep : SeparatedRanks b) (v : X → Section a)
    (θ : Cardinal.{u}) :
    ∃ g : Section a, ∀ x, b x ≤ θ →
      (belowIdeal a (b x)).Eventually (fun i => v x i < g i) := by
  classical
  induction θ using Cardinal.lt_wf.induction with
  | ind θ ih =>
  by_cases hθ : ℵ₀ ≤ θ
  · rcases isRegular_or_isSingular hθ with h | h
    · obtain ⟨ρ,hρ,cap⟩ := sep θ h
      obtain ⟨g,hg⟩ := ih ρ hρ
      by_cases ht : ∃ y, b y = θ
      · obtain ⟨y,rfl⟩ := ht
        have aux (i) : ∃ z, v y i < z := by
          letI := Cardinal.noMaxOrder (hr i).aleph0_le
          exact exists_gt _
        choose w hw using aux
        refine ⟨fun i => max (w i) (g i),fun x hx => ?_⟩
        rcases hx.eq_or_lt with e | e
        · obtain rfl := inj e
          exact (belowIdeal a _).eventually_of_forall fun i =>
            (hw i).trans_le (le_max_left _ _)
        exact (belowIdeal a _).eventually_mono (hg x (cap x e))
          (fun _ h' => h'.trans_le (le_max_right _ _))
      exact ⟨g,fun x hx => hg x (cap x (hx.lt_of_ne fun e => ht ⟨x,e⟩))⟩
    obtain ⟨S,d,hs,hd,_⟩ := singular_factors h
    obtain ⟨g,hg⟩ := ih #S (hs.trans_lt h.cof_ord_lt)
    choose f hf using fun i => ih (d i) (hd.below i)
    obtain ⟨w,hw⟩ := progressive_directed hr hp (Order.succ #S) S (Order.lt_succ _) f
    refine ⟨fun i => max (g i) (w i),fun x hx => ?_⟩
    rcases le_or_gt (b x) #S with l | l
    · exact (belowIdeal a _).eventually_mono (hg x l)
        (fun _ h' => h'.trans_le (le_max_left _ _))
    obtain ⟨j,hj⟩ := hd.tend _ (hx.lt_of_ne (fun e => h.not_isRegular (e ▸ hb x)))
    have ev := below_mono a (Order.succ_le_of_lt l) _ (hw j)
    exact (belowIdeal a _).eventually_mono
      ((belowIdeal a _).eventually_and (hf j x (hj j le_rfl).le) ev)
      fun _ hi => (hi.1.trans_le hi.2.1).trans_le (le_max_right _ _)
  exact ⟨fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩,fun x hx =>
    (hθ ((hb x).aleph0_le.trans hx)).elim⟩

/-- One simultaneous strict bound using a different ideal in each row. -/
theorem SeparatedRanks.bound (sep : SeparatedRanks b)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (inj : Function.Injective b) (hb : ∀ x, Possible a (b x))
    (v : X → Section a) :
    ∃ g : Section a, ∀ x,
      (belowIdeal a (b x)).Eventually (fun i => v x i < g i) := by
  obtain ⟨g,hg⟩ := ranked_bound_to hr hp (fun x => (hb x).1) inj sep v #(Section a)
  exact ⟨g,fun x => hg x (hb x).upper⟩

end InfinitaryCombinatorics.PCF
