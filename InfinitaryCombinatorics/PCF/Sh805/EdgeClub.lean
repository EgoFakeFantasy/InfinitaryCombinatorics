import InfinitaryCombinatorics.PCF.Sh805.OmegaSquareClub

/-!
# Intermediate limit blocks below a regular ω² cap

No arithmetic hypotheses on the interval between the source and
the terminal value are used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem intermediate_omegaStep (hχ : χ < ξ) (hl : Order.IsSuccLimit ξ)
    (m : ℕ) (hm : ξ ≤ omegaStep^[m] χ) :
    ∃ l < m, ξ = omegaStep^[l+1] χ := by
  induction m with
  | zero => exact (hχ.not_ge hm).elim
  | succ m ih =>
    rcases le_or_gt ξ (omegaStep^[m] χ) with h|h
    · obtain ⟨l,hl',he⟩ := ih h
      exact ⟨l,Nat.lt_succ_of_lt hl',he⟩
    refine ⟨m,Nat.lt_succ_self _,le_antisymm hm ?_⟩
    rw [Function.iterate_succ_apply']
    apply ciSup_le
    intro n
    suffices h' : finStep (omegaStep^[m] χ) n < ξ from h'.le
    induction n with
    | zero => exact h
    | succ n ih => rw [finStep_succ]; exact hl.succ_lt ih

theorem omegaStep_cof_eq (hχ : ℵ₀ ≤ χ) :
    (omegaStep χ).ord.cof = ℵ₀ := by
  let b (i : ULift.{u} ℕ) := finStep χ (i.down+1)
  have hb : FactorLimit b (omegaStep χ) := by
    refine ⟨aleph0_pos.trans_le (hχ.trans (lt_omegaStep _).le),fun ν hν => ?_⟩
    obtain ⟨n,hn⟩ := below_omegaStep hν
    exact ⟨⟨n⟩,hn,finStep_lt_omegaStep _ _⟩
  have hs := (omegaStep_singular hχ).aleph0_le
  exact le_antisymm (by simpa only [mk_uLift,mk_nat,lift_aleph0] using hb.cof_le)
    (isRegular_cof (isSuccLimit_ord hs)).aleph0_le

end InfinitaryCombinatorics.PCF

/-!
# The limit of the actual missing-height labels

The labels are indexed by the cofinality of the missing cut, not
by the cofinality of all height graphs. Their limit below the cap
forces that index to be countable.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem height_labels_in_blocks {b : Point θ → Cardinal.{u}}
    (hθ : θ.IsRegular) (ht : τ.IsRegular) (hk : ℵ₀ ≤ χ)
    (hb : StrictMono b) (hl : ∀ t, χ < b t) (hu : ∀ t, b t < τ)
    (hr : ∀ t, (b t).IsRegular) {m : ℕ} (hm : τ ≤ omegaStep^[m] χ) :
    ∃ l < m, ∃ ξ, ξ = omegaStep^[l+1] χ ∧ ξ.IsSingular ∧ χ < ξ ∧
      ξ < τ ∧ ξ.ord.cof = θ ∧ θ = ℵ₀ ∧ Factors b ξ := by
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  let ξ := ⨆ t, b t
  have hlt (t) : b t < ξ := by
    obtain ⟨s,hs⟩ := exists_gt t
    exact (hb hs).trans_le (le_ciSup Cardinal.bddAbove_of_small s)
  have he (ρ) (hρ : ρ < ξ) : ∃ t, ρ < b t := by
    by_contra! hn
    exact hρ.not_ge (ciSup_le hn)
  have hlim : Order.IsSuccLimit ξ := by
    apply (isLUB_ciSup (f := b) Cardinal.bddAbove_of_small).isSuccLimit_of_notMem
      (range_nonempty _)
    rintro ⟨t,ht⟩
    exact (hlt t).ne ht
  obtain ⟨t⟩ := point_nonempty hθ
  have hχ := (hl t).trans (hlt t)
  have hle : ξ ≤ τ := ciSup_le fun x => (hu x).le
  obtain ⟨l,hlm,heq⟩ := intermediate_omegaStep hχ hlim m (hle.trans hm)
  have hc := (cof_ord_of_cardinal_sequence hb hlt he).trans
    ((Ordinal.cof_toType _).trans hθ.cof_ord)
  rw [Function.iterate_succ_apply'] at heq
  have hα := hk.trans (le_iterate_omegaStep χ l)
  have hs : ξ.IsSingular := heq.symm ▸ omegaStep_singular hα
  have hco : θ = ℵ₀ := hc.symm.trans (by rw [heq]; exact omegaStep_cof_eq hα)
  refine ⟨l,hlm,ξ,by rw [Function.iterate_succ_apply']; exact heq,hs,hχ,
    lt_of_le_of_ne hle (fun e => hs.not_isRegular (e.symm ▸ ht)),hc,hco,hr,hlt,?_⟩
  intro ρ hρ
  obtain ⟨x,hx⟩ := he ρ hρ
  exact ⟨x,fun y hy => hx.trans_le (hb.monotone hy)⟩

theorem Factors.edge_representation {b : Point θ → Cardinal.{u}}
    (hb : Factors b ξ) (hs : ξ.IsSingular) (hc : ξ.ord.cof = θ)
    (hθ : θ.IsRegular) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ)) :
    GammaRepresentable ξ (Order.succ ξ.ord.cof) ℵ₀ τ := by
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter (Point θ))).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  exact GammaRepresentable.of_product hs (Order.succ_le_iff.mpr hs.cof_ord_lt)
    (Order.lt_succ_iff.mpr ((mk_ord_toType _).trans hc.symm).le)
    hb.regular hb.below hj (complete_aleph0 _)
    (fun ρ hρ => tail_eventually_iff.mpr (hb.tend ρ hρ)) ht h

end InfinitaryCombinatorics.PCF

/-!
# A nonstandard boundary inside the square has an unnamed ω-limit

The heights are read by the given U. Both the actual strictly
increasing sequence of cofinalities and its true tail product are
retained; the intermediate limit cannot be a prescribed ω-block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

/-- An ordered cofinal sequence of misses with a true tail product.
Its label limit sits at a block endpoint missing from the *entire*
prescribed list. -/
def UnnamedHeightEdge (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (χ τ : Cardinal.{u}) (m : ℕ) : Prop :=
  ∃ l < m, 0 < l ∧ ∃ ξ, ξ = omegaStep^[l+1] χ ∧ ξ.IsSingular ∧ ξ.ord.cof = ℵ₀ ∧
    χ < ξ ∧ ξ < τ ∧ (∀ t, omegaStep (k t) ≠ ξ) ∧
    GammaRepresentable ξ (Order.succ ξ.ord.cof) ℵ₀ τ ∧ τ ≤ pseudopower ξ ∧
    ∃ (f : Point (ℵ₀ : Cardinal.{u}) → Point δ → ℕ)
      (b : Point (ℵ₀ : Cardinal.{u}) → Cardinal.{u}),
      HeightCutChain U (MissingHeight (rowArray k) (fun j n => (j,n+1)) U τ) ℵ₀ f ∧
      (∃ x, ∀ y ≥ x, HeightDiverges U (f y)) ∧ StrictMono b ∧ Factors b ξ ∧
      (∀ x, χ < b x ∧ b x < τ ∧
        HasTrueCofinality (frame (pairedRow k (f x)) U) (length (b x))) ∧
      HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ)

theorem CutLaw.unnamed_edge (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hτ : τ.IsRegular) (hn : τ ∉ range (horizontalRow k 0))
    {m : ℕ} (hm : τ ≤ omegaStep^[m] (k i))
    (hh : NonstandardHeightCut (rowArray k) (fun j n => (j,n+1)) U τ) :
    UnnamedHeightEdge k U (k i) τ m := by
  obtain ⟨θ,hθ,f,b,hf,hd,hb,hv,hT⟩ := hh
  have ht (x) : HasTrueCofinality (frame (pairedRow k (f x)) U) (length (b x)) :=
    (raw_height_iff hk hp h.ultra _ _).mp (hv x).2.2
  have hl (x) : k i < b x :=
    h.lower hc hg hi hs (fun j => finStep_regular (hk j) (f x j))
      (fun j => lt_finStep_succ _ (f x j)) (ht x)
  obtain ⟨l,hlm,ξ,he,hs',hx,hxt,ho,heθ,ha⟩ := height_labels_in_blocks hθ hτ (hk i)
    hb hl (fun x => (hv x).1) (fun x => (hv x).2.1) hm
  subst heθ
  have hfull := hT (by
    rintro ⟨j,_|n⟩
    · exact (hk j).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk j).trans_lt (lt_finStep_succ _ n))
  have hr := ha.edge_representation hs' ho hθ hτ hfull
  have hu := hr.le_pp.trans_eq (ppGammaStrict_cof hs')
  have hi' (t) (he' : omegaStep (k t) = ξ) : False := by
    rw [← he',hw] at hu
    exact hn ⟨t,le_antisymm (Order.succ_le_iff.mpr (he'.trans_lt hxt)) hu⟩
  refine ⟨l,hlm,?_,ξ,he,hs',ho,hx,hxt,hi',hr,hu,f,b,hf,hd,hb,ha,
    fun x => ⟨hl x,(hv x).1,ht x⟩,hfull⟩
  exact Nat.pos_of_ne_zero (fun ez => hi' i (by simpa [ez] using he.symm))

end InfinitaryCombinatorics.PCF

/-!
# A genuine fixed-row transpose skips the whole ω² interval

The escape condition for a fixed site excludes every site in its
ω-block. We need only finitely many such exclusions at a time.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem FiniteRowTranspose.past (h : FiniteRowTranspose k U τ)
    (hχ : ℵ₀ ≤ χ)
    (hlo : ∀ n : ℕ, ∀ ρ, HasTrueCofinality
      (frame (pairedRow k (fun _ => n)) U) (length ρ) → χ < ρ)
    (hs : χ.IsSingular) (m : ℕ) :
    omegaStep^[m] χ < τ := by
  obtain ⟨b,ht,⟨d,hd⟩,_,he⟩ := h
  have hstep (l : ℕ) : ∃ r : ℕ, ∀ n ≥ r, ∀ j,
      finStep (k j) (n+1) = b n → omegaStep^[l] χ ≤ k j := by
    induction l with
    | zero =>
      refine ⟨0,fun n _ j hj => le_of_not_gt fun hlt => ?_⟩
      exact (finStep_lt hlt hs (n+1)).not_ge ((hlo n _ (ht n)).le.trans_eq hj.symm)
    | succ l ih =>
      obtain ⟨r,hr⟩ := ih
      rw [Function.iterate_succ_apply']
      let α := omegaStep^[l] χ
      have hex : ∃ t : ℕ, ∀ n ≥ t, ∀ j, finStep (k j) (n+1) = b n →
          omegaStep (k j) ≠ omegaStep α := by
        by_cases h' : ∃ x, omegaStep (k x) = omegaStep α
        · obtain ⟨x,hx⟩ := h'
          rw [← hx]
          exact he x
        exact ⟨0,fun _ _ j _ h => h' ⟨j,h⟩⟩
      obtain ⟨t,ht'⟩ := hex
      refine ⟨max r t,fun n hn j hj => le_of_not_gt fun hlt => ?_⟩
      have hα := hχ.trans (le_iterate_omegaStep χ l)
      exact ht' n ((le_max_right _ _).trans hn) j hj
        (le_antisymm (omegaStep_le hlt (omegaStep_singular hα))
          (omegaStep_monotone (hr n ((le_max_left _ _).trans hn) j hj)))
  obtain ⟨r,hr⟩ := hstep m
  obtain ⟨hlt,j,hj⟩ := hd (max d r) (le_max_left _ _)
  exact (hr _ (le_max_right _ _) j hj).trans_lt
    (((lt_finStep_succ _ _).trans_eq hj).trans hlt)

end InfinitaryCombinatorics.PCF

/-!
# A genuine last miss or an unnamed intermediate block

Every height test below is on the original ultrafilter. In particular
a last miss gives equality at *every* strictly higher height, not only
at the adjacent successor. No selectivity assumption is made.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

def SameLawLast (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (χ τ : Cardinal.{u}) : Prop :=
  ∃ g, HeightDiverges U g ∧ ∃ ν, χ < ν ∧ ν ≠ τ ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length ν) ∧
    ∀ f, (U.Eventually fun j => g j < f j) →
      HasTrueCofinality (frame (pairedRow k f) U) (length τ)

theorem CutLaw.same_law_edge (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    {m : ℕ} (hm : τ ≤ omegaStep^[m] (k i)) :
    SameLawLast k U (k i) τ ∨ UnnamedHeightEdge k U (k i) τ m := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  have hr' (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr' h.ultra
  have hτ : τ.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  have he : U.Eventually (· ∈ C) := U.eventually_mono h.sites (fun _ hj => hj.1)
  rcases bad_height_boundary hk hp hw hr h.ultra he hlt hn ht with
    ⟨g,hd,hmiss,hh⟩|hns|⟨_,htr⟩
  · obtain ⟨ν,_,ht'⟩ := ultra_tcf_indexed (a := pairedRow k g)
      (fun j => finStep_regular (hk j) (g j)) h.ultra
    have hl := h.lower hc hg hi hs (fun j => finStep_regular (hk j) (g j))
      (fun j => lt_finStep_succ _ (g j)) ht'
    exact Or.inl ⟨g,hd,ν,hl,fun heq =>
      hmiss ((raw_height_iff hk hp h.ultra _ _).mpr (heq ▸ ht')),ht',
      fun f hf => (raw_height_iff hk hp h.ultra _ _).mp (hh f hf)⟩
  · exact Or.inr (h.unnamed_edge hk hp hc hg hi hs hw hτ hn hm hns)
  exact ((htr.past (hk i) (fun n _ hv => h.lower hc hg hi hs
    (fun j => finStep_regular (hk j) n) (fun _ => lt_finStep_succ _ n) hv) hs m).not_ge hm).elim

theorem CutLaw.last_of_double (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hm : τ ≤ omegaStep (omegaStep (k i))) :
    SameLawLast k U (k i) τ := by
  rcases h.same_law_edge hk hp hc hg hx hs hw hr hlt ht hn (m := 2) hm with
    ho|⟨l,hl,hl',ξ,he,_,_,_,hx,_⟩
  · exact ho
  have eq : l = 1 := by omega
  subst l
  exact (hx.not_ge (hm.trans_eq he.symm)).elim

end InfinitaryCombinatorics.PCF

/-!
# The same-law edge at stationary terminal failures

This implication uses the original quantifiers in the premise.
Only a bad value in the low branch is assigned the edge alternative;
larger escapes are not excluded.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_edge_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) E ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      PcfProject.Stationary {i | i ∈ StrictLimitPoints E ∧ (k i).IsSingular ∧
        ∃ S ⊆ E, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          TerminalAlternative k S i U τ ∧
          (τ ≤ omegaStep (omegaStep (k i)) → SameLawLast k U (k i) τ) ∧
          (τ ≤ omegaSquareStep (k i) → Order.cof (Iio i) = ℵ₀ ∧
            (∃ Y ⊆ S, U.Eventually (· ∈ Y) ∧ ExactTerminalAt k Y i τ) ∧
            (SameLawLast k U (k i) τ ∨ ∃ m, τ ≤ omegaStep^[m] (k i) ∧
              UnnamedHeightEdge k U (k i) τ m)) ∧
          (Order.cof (Iio i) ≠ ℵ₀ → omegaSquareStep (k i) < τ ∧
            ∀ m : ℕ, PureEscapeWindow k S i τ m) ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_square_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,hsmall,hcase⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hr' (n : ℕ) (ρ) (hl : ρ < μ)
      (hsup : OnSupport (fun j => finStep (k j) (n+1)) S ρ) :=
    hr n ρ hl (hsup.mono hsub)
  refine ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,
    hU.last_of_double h0 hp hc hg hx hs hw hr' ht hτ hn,?_,hcase⟩
  intro hs'
  refine ⟨(hsmall hs').1,(hsmall hs').2,?_⟩
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hU.ultra
  have hreg : τ.IsRegular := unique_tcf _ hρ' hτ ▸ hρ
  obtain ⟨m,hml⟩ := regular_below_square hreg ((h0 i).trans_lt hlt) hs'
  exact (hU.same_law_edge h0 hp hc hg hx hs hw hr' ht hτ hn hml).imp_right
    (fun he' => ⟨m,hml,he'⟩)

end InfinitaryCombinatorics.PCF
