import InfinitaryCombinatorics.PCF.AllLateColumnGap

/-!
# One threshold, two independently refinable stationary sources, and all genuine opposite laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
structure ColumnGap (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (S T D : Set (Point δ)) (a : ℕ) (p : Point δ → Cardinal.{u}) : Prop where
  misses : MissesColumn k G S T a
  mixed : ∀ i ∈ T, ∀ τ, OnSupport (rowArray k) (columnMenu S a) τ →
    τ ∉ Icc (finStep (k i) (a+1)) (horizontalRow k 0 i)
  pure : ∀ i ∈ T, ∀ n ≥ a, ∀ τ, OnSupport (horizontalRow k (n+1)) S τ →
    τ ∉ Ico (k i) (finStep (omegaStep (k i)) (n+1))
  full : ∀ i ∈ T ∩ D, ∀ U, CutLaw S i U → FullRowsOn k U i a (p i)

theorem MissesColumn.raise (v : MissesColumn k G S T a) (hn : a ≤ n) :
    MissesColumn k G S T n := by
  intro i hi x hx
  exact v i hi x ⟨hx.1,hx.2.imp_right fun h => hn.trans_lt h⟩

theorem TerminalColumnPair.gap (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (v : MissesColumn k G S T a)
    (hs : S ⊆ E) (ha : d ≤ a) (hb : b ≤ a) (hω : 0 < a) :
    ColumnGap k G S T D a p := by
  refine ⟨v,?_,fun i hi n hn _ ht => v.pure_hole h hd z.left z.right hs hi hn (hb.trans hn) ht,
    fun i hi _ u => z.full_read h hd v hs hi ha hb hω u⟩
  rintro i hi τ ht ⟨hl,hu⟩
  exact v.mixed_hole h z.right hi ht
    ⟨((finStep_strictMono _).monotone (Nat.succ_le_succ hb)).trans hl,hu⟩

end InfinitaryCombinatorics.PCF
