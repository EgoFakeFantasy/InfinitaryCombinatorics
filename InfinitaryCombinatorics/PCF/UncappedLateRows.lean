import InfinitaryCombinatorics.PCF.AnchoredEscapeTail

/-!
# One anchor suffices to read all late rows beyond a fixed block

We use the actual outer law U, choose m first, and then an
anchor. The construction also works at countable cofinality.
It does not claim that V is U or that one V works for all m.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem TerraceReflection.screens (h : TerraceReflection k μ B C D)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : TerminalDefect k μ U τ) (m : ℕ) :
    U.Eventually fun j => ∃ V, CutLaw C i V ∧ RowAnchor μ B j V ∧
      ∃ σ, ScreenedRows k i τ σ m V := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hU.strict_limit)
  have hs := hc.singular hg hlim hu (hk i)
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  have hf := raw_height_trap h0 hp hw hB hU.ultra ht.value
  have he := hf.pure_iterate_exit (h0 i) h0 hw hτ ht.missing m
  apply U.eventually_mono (U.eventually_and hU.sites he)
  rintro j ⟨hj,hj'⟩
  obtain ⟨Y,hy,_,hl,V,hV,hjv⟩ := h i hi j hj.1 hj.2
  exact ⟨V,hV.enlarge hy,hjv,hjv.screened_rows h0 hp hc hg hs hB hl hV ht.below hj'⟩

theorem ScreenedRows.above_of_short (h : ScreenedRows k i τ σ m V)
    (hlt : τ ≤ omegaStep^[m] (k i)) :
    τ < σ ∧ ∃ a : ℕ, ∀ n ≥ a, ∃ ν, τ < ν ∧ ν ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) := by
  obtain ⟨a,ha⟩ := h.2
  have all (n) (hn : a ≤ n) : ∃ ν, τ < ν ∧ ν ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) := by
    obtain ⟨ν,hν,hv,he⟩ := ha _ hn
    refine ⟨ν,?_,hν,hv⟩
    rcases he with hx|⟨hx,t,ht,heq⟩
    · exact hx
    exact False.elim (hx.not_ge (((hlt.trans ht).trans (lt_finStep_succ _ _).le).trans_eq heq))
  obtain ⟨_,hlt',hle,_⟩ := all a le_rfl
  exact ⟨hlt'.trans_le hle,a,all⟩

end InfinitaryCombinatorics.PCF
