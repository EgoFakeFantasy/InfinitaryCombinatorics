import Formalizations.UniversalNull.OverlapTrace

/-! Reopening all open upper bounds determines the upper bound of a measurable event. The proof only compares clopen sets and covers in the two internal models. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
  (nat : N₀.IsOmega (ι w)) {P' A' B' X' Y' U' V' K' W' : N₀.Domain}
  (py' : N₀.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "member" => image_member_l ι inj all

include Z Z' inj all hw py nat py' in
theoremₛ open_core_bound (book : ClosedBook_d M w P K) (mx : Meas_d pairs w P X)
    (core : Cores_d N₀ (ι w) P' (ι K) (ι X) X')
    (upper : ∀ T, Open_d M w P T → M.MemberSubset X T → ∀ V',
      Reopen_d N₀ (ι w) P' (ι P) (ι T) V' → Open_d N₀ (ι w) P' V' →
        Almost_d tar (ι w) P' Y' V') :
    Almost_d tar (ι w) P' Y' X' := by
  intro i hi
  obtain_dep ⟨k,hk,rfl⟩ := (all _ _).mp hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 k hk
  obtain_dep ⟨U,C,err,cl,out⟩ := mx.2 j hj
  obtainₛ T,un := ⟪U ∪ C⟫
  have op := open_union err.1 (open_of_clopen cl) un
  have sub : M.MemberSubset X T := by
    intro x h
    by_cases xu : M.mem x U
    · exact (un _).mpr (.inl xu)
    exact (un _).mpr (.inr ((out _ xu).mp h))
  obtain_dep ⟨V',tv,vo⟩ := reopen Z' (ι w) P' (ι P) (ι T)
  obtain_dep ⟨U',eu,err'⟩ := reopen_error Z Z' ι inj all hw py nat py' err hj
  obtain_dep ⟨C',ec⟩ := expand Z' (ι w) P' (ι C)
  have near := core_sandwich Z Z' ι inj all hw py nat py' book err.1 eu cl ec core core
    (fun y yx yu => (out y yu).mp yx) (fun y yc yu => (out y yu).mpr yc)
  have jj := (member).mpr hj
  obtain_dep ⟨W',ew,miss⟩ := upper T op sub V' tv vo _ jj
  obtain_dep ⟨O,eo,union⟩ := error_add Z' nat py' jj ((member).mpr sj.predecessor_mem) err' ew
  refine ⟨O,eo,?_⟩
  intro x h no
  apply (union x).mpr
  by_cases xv : N₀.mem x V'
  · left
    apply Classical.byContradiction
    intro off
    apply no
    apply (near x off).2
    obtain_dep ⟨xp,m,hm,loc⟩ := (tv _).mp xv
    refine (ec x).mpr ⟨xp,?_⟩
    intro n hn
    obtain_dep ⟨l,hl,ml,nl⟩ := join_nat Z' nat hm hn
    by_contra failed
    apply off
    refine (eu _).mpr ⟨xp,l,hl,?_⟩
    intro y yp xy
    obtain ⟨a,ha,rfl⟩ := (all _ _).mp yp
    rcases (un _).mp ((member).mp (loc _ yp (trim ml xy))) with au | ac
    · exact (member).mpr au
    exact (failed ⟨ι a,(member).mpr ac,trim nl xy⟩).elim
  exact .inr (miss _ h xv)

include inj all in
theoremₛ trace_into_reopen (old : N₀.MemberSubset (ι P) P') (cl : Clopen_d N₀ (ι w) P' A')
    (trace : ∀ x, M.mem x P → N₀.mem (ι x) A' → M.mem x U)
    (re : Reopen_d N₀ (ι w) P' (ι P) (ι U) U') : N₀.MemberSubset A' U' := by
  obtain_dep ⟨sub,n,hn,dec⟩ := cl
  intro x hx
  refine (re _).mpr ⟨sub _ hx,n,hn,?_⟩
  intro y yp xy
  obtain ⟨v,hv,rfl⟩ := (all _ _).mp yp
  exact (member).mpr (trace _ hv (dec _ hx _ (old _ yp) xy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
