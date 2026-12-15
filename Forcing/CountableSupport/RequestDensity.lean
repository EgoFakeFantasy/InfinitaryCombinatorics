import RequestRecursion

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω b δ F T γ D V E p : M.Domain}

/-- The data needed to run internal recursion. The invariant can
depend on additional ground parameters. -/
def Serial (ω b F T γ D V E : M.Domain) : Prop :=
  ∃ A N, M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ ∧
    ∃ m, ∃ (η : Env M m) (θ : BinarySchema (m+8)) (good : M.Domain → M.Domain → Prop),
      (∀ i x, θ.denote (requestEnv η F T b D V N A E) i x ↔ good i x) ∧
      (∀ i x, good i x → Row_pr_thread_d pairs F T b D N A i x) ∧
      (∃ x, good b x) ∧
      ∀ i j x, M.mem i ω → M.SuccessorOf j i → good i x →
        ∃ y, good j y ∧ Row_pr_advance_d pairs F T b D V N A E i x y

/-- Turn the single fused condition into simultaneous density for
all requests below an actual strengthening of the starting condition.
The compatible refinement uses the first request. -/
theorem dense_requests {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hp : M.mem p D) (below : ∀ i W r, Entry_d M i W E → M.mem r W → Entry_d M r p V)
    (serial : Serial Z ω b F T γ D V E) :
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧ ∀ i, M.mem i ω → ∀ r, M.mem r D → Entry_d M r q V →
      ∃ W s, Entry_d M i W E ∧ M.mem s D ∧ Entry_d M s r V ∧
        ∃ t, M.mem t W ∧ M.mem t D ∧ Entry_d M s t V := by
  obtain_dep ⟨A, N, cof, m, η, θ, good, law, state, ⟨x, init⟩, step⟩ := serial
  obtain_dep ⟨q, hq, _, hits⟩ := fuse_serial Z hw rule it lim hd hv cof η θ good law state init step
  have O := (it.1.stages γ D V hd hv).order
  have nz y (hy : M.mem y D) : y ≠ D := fun h => KP.mem_irrefl_d kp D (h ▸ hy)
  obtain_dep ⟨G, g, gq⟩ := internal_generic_l O enum onto hq (nz q hq)
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨W, t, ow, gt, tw⟩ := hits G g gq o ho
  obtain_dep ⟨u, gu, uq, up⟩ := g.directed q p gq (g.upward t p gt hp (below o W t ow tw))
  refine ⟨u, (g.proper u gu).1, up, fun i hi r hr ru => ?_⟩
  obtain_dep ⟨U, gen, gr⟩ := internal_generic_l O enum onto hr (nz r hr)
  have gq' := gen.upward r q gr hq (O.trans r u q hr (g.proper u gu).1 hq ru uq)
  obtain_dep ⟨L, v, il, gv, vl⟩ := hits U gen gq' i hi
  obtain_dep ⟨s, gs, sr, sv⟩ := gen.directed r v gr gv
  exact ⟨L, s, il, (gen.proper s gs).1, sr, v, vl, (gen.proper v gv).1, sv⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
