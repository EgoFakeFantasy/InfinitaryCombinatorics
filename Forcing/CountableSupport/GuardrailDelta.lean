import GuardrailBound

/-! The indexed Δ-system lemma for finite supports. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
variable (J : kpair_convention_l.Interpretation M) in
set_predicate Delta_d / delta_m (w κ A T U R) in M using J :=
  ⟪U ⊆ A ∧ Often_d(κ,U) ∧ finite_sat_l(w,R) ∧
    (∀ i ∈ U, ∀ x ∈ R, entry_sat_l(i,x,T)) ∧ Packed_d(R,T,U)⟫

/-- Full cofinal thinning at every uncountable regular cardinal.
If a maximal packing were bounded, then the union of its petals
would be small and almost every remaining row would miss it. -/
theoremₛ delta (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs κ) (big : M.mem w κ)
    (co : Often_d M κ A) (rows : FiniteRows_d pairs w A T) :
    ∃ U R, Delta_d pairs w κ A T U R := by
  obtain_dep ⟨B,R,n,sub,hb,hn,ok,rare⟩ := sparse Z hw reg big co rows
  obtain_dep ⟨U,ub,packed,cover⟩ := pack Z hw R T B
  obtain_dep ⟨i,hi,_⟩ := hb.2 w big
  obtain_dep ⟨X,⟨m,hm,mx⟩,xt⟩ := rows i (sub i hi)
  have fr : fin w R := ⟨m,hm,subset_size Z (fun x hx => (xt x).mpr ((ok i hi).1 x hx)) mx⟩
  refine ⟨U,R,fun j hj => sub j (ub j hj),?_,fr,fun j hj => (ok j (ub j hj)).1,packed⟩
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨j,hj,uj⟩ := bounded Z reg.isLimitOrdinal (fun i hi => hb.1 i (ub i hi)) no
  have iw : M.IsInfiniteCardinal pairs w w := ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩
  obtain_dep ⟨μ,lt,inf,_,sz⟩ := Cones.common Z reg.1.1 iw big hj
  obtain_dep ⟨W,smallW,law⟩ := petals Z hw inf (subset_size Z uj sz) hn
    (R := R) (T := T) (fun i hi => (ok i (ub i hi)).2)
  obtain_dep ⟨a,ha,stop⟩ := stops Z reg lt smallW hb.1 (T := T)
    (fun x hx => rare x ((law x).mp hx).1)
  obtain_dep ⟨k,hk,jk,ak⟩ := high Z reg hb hj ha
  have outside : ¬ M.mem k U := fun h => KP.mem_irrefl_d kp j
    ((reg.1.1.mem hj).transitive k (uj k h) j jk)
  obtain_dep ⟨l,hl,x,lx,kx,out⟩ := cover k hk outside
  exact stop x ((law x).mpr ⟨out,l,hl,lx⟩) k hk ak kx

variable (J : kpair_convention_l.Interpretation M) in
set_predicate DeltaLaw_d / deltaLaw_m () in M using J :=
  ⟪∀ w κ A T, Formula.satisfies_isOmega_iff(w) → Target_d(w,κ) →
    Often_d(κ,A) → FiniteRows_d(w,A,T) → ∃ U R, Delta_d(w,κ,A,T,U,R)⟫

noncomputable def deltaLaw : Sentence := ⟨deltaLaw_m,deltaLaw_m_freeClosed⟩

theoremₛ derives_delta : Derives ZFC deltaLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  exact (deltaLaw_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ hw t => delta C hw t.1 t.2

end Guardrail
end InfinitaryCombinatorics.CountableSupport
