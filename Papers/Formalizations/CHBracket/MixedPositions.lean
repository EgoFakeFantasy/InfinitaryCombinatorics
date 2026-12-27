import Formalizations.CHBracket.MeasurableRelative

/-!
# The two checked ordinals in the mixed extension

A formula with two bound variables records the positions of the old
first uncountable cardinal and the iteration length in the extension.
It is evaluated by the forcing relation of the ground model.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Positions_d / positions_m (X k) bound in M using I :=
  ⟪(∃ w, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(X,w) ∧ hartogs_sat_l(k,X)) ∧
    atCardinals_sat_l(X,k)⟫

set_predicate Pins_d / pins_m (D V b X k) in M :=
  ⟪∃ s t, check_sat_l(b,X,s) ∧ check_sat_l(b,k,t) ∧
    ∀ p ∈ D, force_closed_read_l[⟨positions_m,positions_m_freeClosed⟩]
      (rowₛ[s,t] ,D,V,D,p,D)⟫

theorem Mixed.checked_result (A : Mixed M) (s : A.Strong) :
    Positions_d (pairing A.map.zfc) (A.e A.P.X) (A.e A.length) := by
  obtain ⟨Q,bg⟩ := A.P.background A.count A.ready.2.1 A.last A.gen A.map
  refine ⟨⟨_,A.map.nat,A.map.first,A.second⟩,A.e A.P.ω,Q,bg,A.strong_colors s,?_⟩
  intro rainbow
  have neg := (A.negative_model s).2 (negate Unordered.strong)
    (.inr (.inr (.inr (.inr (.inl rfl)))))
  apply (neg_iff (A.e A.P.ω) _).mp neg
  apply (Unordered.strong_at (ZFC.models_zf_l A.map.zfc)).mpr
  rw [at_env _ (A.e A.P.ω)]
  exact (Object.strong_sat_l (pairing A.map.zfc) A.map.zfc.1 _).mpr
    ⟨_,_,_,bg.1,bg.2.1,bg.2.2.1,rainbow⟩

theorem Mixed.pins (A : Mixed M) (strong : A.Strong) : Pins_d (M := M) A.D A.V A.P.b A.P.X A.length := by
  have z := ZFC.models_zf_l A.P.z
  have st := (A.P.stable A.last).1
  obtain ⟨s,cs,ns,_⟩ := zf_check_l M z st.base A.P.X
  obtain ⟨t,ct,nt,_⟩ := zf_check_l M z st.base A.length
  obtain ⟨f,onto⟩ := A.count
  refine ⟨s,t,cs,ct,fun p h => ?_⟩
  let ρ : Env M 2 := ⟨Surface.sp_cons s (Surface.sp_cons t Fin.elim0),fun _ => A.D⟩
  have names : ∀ i, Name_d M A.D (ρ.bound i) :=
    Fin.cases ns (Fin.cases nt (fun i => Fin.elim0 i))
  apply forces_countable_l st.order z f onto positions_m positions_m_freeClosed ρ names h
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP z) A.D (eq ▸ h))
  intro U gen _ η vals
  obtain ⟨e,m⟩ := A.P.ground A.last gen
  apply (positions_sat_l (pairing m.zfc) m.zfc.1 η).mpr
  change Positions_d _ (η.bound 0) (η.bound 1)
  rw [qval_unique_l (vals 0) (m.checks _ _ cs),qval_unique_l (vals 1) (m.checks _ _ ct)]
  let B : Mixed M := { A with U := U, gen := gen, e := e, map := m }
  exact B.checked_result strong


theorem Pins_d.read {D V b X k : M.Domain} (h : Pins_d (M := M) D V b X k)
    (z : M.Models ZFC) (order : Cond_order_d M D V D)
    {U} (g : Generic_d M D V D U)
    {e : M.Domain → (extension_l M (ZFC.models_zf_l z) D V D U).Domain}
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    Positions_d (pairing (preserves_zfc_l order z g)) (e X) (e k) := by
  obtain ⟨s,t,cs,ct,f⟩ := h
  obtain ⟨p,hp⟩ := g.inhabited
  let ρ : Env M 2 := ⟨Surface.sp_cons s (Surface.sp_cons t Fin.elim0),fun _ => D⟩
  let η : Env (extension_l M (ZFC.models_zf_l z) D V D U) 2 :=
    ⟨Surface.sp_cons (e X) (Surface.sp_cons (e k) Fin.elim0),fun _ => e D⟩
  have vals : ∀ i, Qval_d M D V D U (ρ.bound i) (η.bound i) :=
    Fin.cases (chk X s cs) (Fin.cases (chk k t ct) (fun i => Fin.elim0 i))
  exact (positions_sat_l _ (preserves_zfc_l order z g).1 η).mp
    ((forcing_closed_truth_l (ZFC.models_zf_l z) order g positions_m positions_m_freeClosed
      ρ η vals).mp ⟨p,hp,f p (g.proper p hp).1⟩)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
