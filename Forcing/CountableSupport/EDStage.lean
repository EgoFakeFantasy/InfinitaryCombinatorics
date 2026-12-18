import EDTransport

/-! Consume an arbitrary prefix name for a family of reals. One order name satisfies every guardrail and the ED specification over the whole prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
section
variable (M : Structure.{u})
set_predicate Seed_d / seed_m (D V k l a) in M :=
  ⟪name_sat_l(D,a) ∧
    force_all_anchor_sat_l[⟨Matrix.baireRows_m (.bound 2) (.bound 1) .newest,
      Matrix.baireRows_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[a,l,k],D,V,D)⟫

set_predicate Stage_d / stage_m (D V k m R a N) in M :=
  ⟪name_sat_l(D,N) ∧
    force_all_anchor_sat_l[⟨realizes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      realizes_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[N,a,R,m,k],D,V,D)⟫
end

theoremₛ read_seed (O : order D V D) (gen : Generic_d M D V D Ω)
    (gb : Ω b) (e : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) (ez : (large).Models ZFC)
    (ck : Check_d M b w k) (cl : Check_d M b γ l)
    {a₀ : (large).Domain} (va : Qval_d M D V D Ω a a₀) (seed : Seed_d M D V k l a) :
    BaireRows_d (pairing ez) (e w) (e γ) a₀ := by
  let ξ : Env (large) 3 :=
    ⟨Surface.sp_cons a₀ (Surface.sp_cons (e γ) (Surface.sp_cons (e w) Fin.elim0)),fun _ => a₀⟩
  have sat := (forcing_closed_truth_l zf O gen (Matrix.baireRows_m (.bound 2) (.bound 1) .newest)
    (Matrix.baireRows_m_freeClosed _ _ _ rfl rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons l (Surface.sp_cons k Fin.elim0)),fun _ => D⟩ : Env M 3)
    ξ (Fin.cases va (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ ck)
      (fun j => Fin.elim0 j))))).mp ⟨b,gb,seed.2 b (gen.proper b gb).1 (gen.proper b gb).2⟩
  exact (Matrix.baireRows_sat_l (pairing ez) ez.1 ξ (.bound 2) (.bound 1) .newest).mp sat

theoremₛ select_factor (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (om : ord μ) (sub : M.MemberSubset γ μ)
    (kit : Kit_d pairs w γ μ θ P o Y A H W)
    (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (hi : M.mem i δ) (ps : Plan_d M S)
    (seq : M.IsSequenceOfLength pairs S i) (term : Terminal_d pairs w b S i D V)
    (cp : Check_d M b P R) (ct : Check_d M b o t)
    (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R U, Pick_d M L h X R U → Requests_d pairs w D V X R U)
    (ck : Check_d M b w k) (cl : Check_d M b γ l) (cm : Check_d M b μ m)
    (seed : Seed_d M D V k l a) :
    ∃ x N, Install_d pairs w b t P H B S x ∧ key x R N t ∧ Stage_d M D V k m R a N := by
  have instance' := term
  obtain_dep ⟨j,F,G,_,it,hd,hv⟩ := instance'
  have row := it.1.stages i D V hd hv
  have name {v r} (c : Check_d M b v r) := check_name_l M (check_range_l M zf) row.base c
  let ρ₀ := ((((Definable.nilEnv a).push k).push m).push R).push a
  let φ : UnarySchema 4 := {code := closedₛ realizes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have names : ∀ j, Name_d M D (ρ₀.bound j) :=
    Fin.cases seed.1 (Fin.cases (name cp) (Fin.cases (name cm)
      (Fin.cases (name ck) (fun j => Fin.elim0 j))))
  obtain_dep ⟨x,N,step,tag,force⟩ := choose_stage Z enum onto hw fixed₀ hi seq term cp ct
    debts req φ ρ₀ names (by
      intro Ω gen K₀ e chk full inj ez F' avail ξ₀ val
      have gb := at_top row.order row.base row.top gen
      have nat := image_omega_l (hEN := ez.1) e inj full zf
        (internal_foundation_l row.order zf gen) hw
        (fun X => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) X (e w))
      have em := image_ordinal_l e inj full Z.1 (internal_foundation_l row.order zf gen) om
      have es : K₀.MemberSubset (e γ) (e μ) := by
        intro y hy
        obtain_dep ⟨z,hz,rfl⟩ := (full γ y).mp hy
        exact (image_member_l e inj full).mpr (sub z hz)
      have ready := image_kit Z ez e inj full hw nat kit
      have input := read_seed Z row.order gen gb e chk ez ck cl (val 0) seed
      obtain_dep ⟨q,pr,tp,cc,ok,real⟩ := realize ez nat em es ready avail input
      refine ⟨q,pr,tp,cc,ok,?_⟩
      have rel : φ.denote ξ₀ q ↔
          Realizes_d (pairing ez) (ξ₀.bound 3) (ξ₀.bound 2) (ξ₀.bound 1) (ξ₀.bound 0) q :=
        readₛ realizes_sat_l (pairing ez) ez.1 (ξ₀.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
      have ek : ξ₀.bound 3 = e w := qval_unique_l (val 3) (chk w k ck)
      have eq : ξ₀.bound 2 = e μ := qval_unique_l (val 2) (chk μ m cm)
      have er : ξ₀.bound 1 = e P := qval_unique_l (val 1) (chk P R cp)
      exact rel.mpr (by rw [ek,eq,er]; exact real))
  obtain ⟨nn,all⟩ := installed_name Z (φ := φ) (ρ₀ := ρ₀) hw ps seq term step tag names
    (fun _ => seed.1) force
  refine ⟨x,N,step,tag,nn,?_⟩
  intro p hp ne
  exact (forces_env_l Z.1 _ φ.code.closed (ρ₀.push N) _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun j => Fin.elim0 j)))))) p).mp (all p hp ne)

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
