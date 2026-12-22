import Formalizations.UniversalNull.MissingCover

/-! The small-set upper bound uses four extra bits of precision.
Two absorb exceptional sets and two dominate the requested multiplier. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (pan : Panel_d pairs B S z D F)
    (through : ∀ Y, M.mem Y D → ∀ a, M.mem a B → M.mem Y a → Vote_d M F a Y)

include hw in
theoremₛ cover_tiny (py : pow P w) (d : Mesh Z hw) (cl : Clopen_d M w P C)
    (cheap : Bound_d pairs w P (d+1+1).val X) (err : Error_d pairs w P (d+1+1).val U)
    (nu : Null_d pairs w P N)
    (cover : ∀ x, M.mem x C → ¬ M.mem x U → ¬ M.mem x N → M.mem x X) :
    Tiny_d pairs w d.val C := by
  obtain ⟨A,B,ea,eb,miss⟩ := cheap _ (d+1+1).mem
  obtain ⟨V,op,lt,nv⟩ := nu.2 _ (d+1+1).mem
  have up := (Mesh.succ (d+1)).predecessor_mem
  obtain ⟨W,ew,ab⟩ := error_add Z hw py (d+1+1).mem up ea eb
  obtain ⟨Y,ey,uv⟩ := error_add Z hw py (d+1+1).mem up err (B := V) ⟨op,lt⟩
  obtain ⟨G,eg,wy⟩ := error_add Z hw py (d+1).mem (Mesh.succ d).predecessor_mem ew ey
  apply eg.2 C cl
  intro x xc
  apply (wy x).mpr
  by_cases xy : M.mem x Y
  · exact .inr xy
  have xx := cover x xc (fun xu => xy ((uv x).mpr (.inl xu)))
    (fun xn => xy ((uv x).mpr (.inr (nv x xn))))
  exact .inl ((ab x).mpr (or_iff_not_imp_left.mpr (miss x xx)))

theorem strict_count {hw : M.IsOmega w} {m q h d u : Mesh Z hw}
    (pos : 0 < q) (low : h ≤ d) (fit : u+h ≤ q+d) (tiny : (m+1+1)*d ≤ u) :
    m*h < q := by
  have up := le_trans tiny (le_trans (le_add_of_nonneg_right h.nonneg) fit)
  rw [add_mul,add_mul,one_mul] at up
  have le := le_of_add_le_add_right up
  rcases d.nonneg.eq_or_lt with eq|hd
  · have he := le_antisymm (le_trans low eq.ge) h.nonneg
    rwa [he,mul_zero]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left low m.nonneg) (lt_of_lt_of_le (grows _ hd) le)

include hw random reg pan through in
theoremₛ rare_trial (m : Mesh Z hw) (ha : M.mem a B) (rep : Represents_d pairs w P D X a)
    (test : M.mem X T) (cheap : Bound_d pairs w P (m+1+1+1+1).val X)
    (err : Error_d pairs w P (m+1+1+1+1).val U) (hn : M.mem n w)
    (unif : UniformCells_d M P T U n) (cells : ResidualCells_d pairs w P D U n Q)
    (fq : fin Q) (inh : ∃ Y, M.mem Y Q) : ¬ Enough_d pairs F m.val a Q := by
  obtain ⟨C,cut,dec⟩ := missing_set Z P U Q F n a
  obtain ⟨N,nu,cover⟩ := missing_cover Z hw random reg pan through ha rep test unif cells cut
  have py := random.2.1.1
  have tiny := cover_tiny Z hw py (m+1+1) ⟨fun x h => ((cut x).mp h).1,n,hn,dec⟩ cheap err nu cover
  obtainₛ W,pw := ⟪𝒫(n)⟫
  obtain ⟨A,wa⟩ := words Z n C
  have fw := small_words Z hw hn pw
  have fa := ZF.finite_subset_l pairs zf fw (Y := A) (fun x h => (pw x).mpr ((wa x).mp h).2)
  obtain ⟨H,mask⟩ := slice_exists Z F a Q
  have fh := slice_fin Z fq mask
  have rate := missing_counts Z hw random hn cells cut wa pw mask fw fa fq fh
  have lt := strict_count Z (hw := hw) ((size_pos fq).mpr inh) rate.1 rate.2
    (level_tiny Z hw py hn dec wa pw fa fw (m+1+1) tiny)
  intro yes
  have high := (rate_iff Z m fq).mp yes
  rw [votes_eq Z hw fq mask] at high
  exact lt.not_ge high

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
