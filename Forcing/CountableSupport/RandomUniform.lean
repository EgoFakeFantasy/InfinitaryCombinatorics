import RandomJoin

/-! One index works uniformly at the limit even for nonstandard cutoffs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
theoremₛ keep_old (part : Partition_d pairs w J) (mix : Insert_d M J l H U T)
    (succ : M.SuccessorOf j l) (safe : Window_d pairs E J x n d j T q) :
    Window_d pairs E J x n d l H q := by
  intro a ha k hk kn ka v hit
  exact safe a ((succ a).mpr (.inl ha)) k hk kn ka v (restrict_column Z part mix ha ka hit)

section
variable {L : Structure.{u}} (z₀ : L.Models ZFC) (e₀ : M.Domain → L.Domain)
    (inj : Function.Injective e₀) {X₀ F₀ : L.Domain}
include inj

/-- Propagate a finite or infinite cutoff through one relay. -/
theoremₛ outcome_before (part : Partition_d pairs w J) (O : Cond_order_d M D V D)
    (bank : Stock_d M w D V Q) (gen : Generic_d M D V D Ω)
    (fn : L.IsSetFunction (pairing z₀) F₀) (rel : Relay Z e₀ w D V Q E J x i Y U X₀ F₀)
    (good : Outcome Z e₀ w Q E J x d Ω F₀) :
    Outcome Z e₀ w Q E J x d Ω X₀ := by
  obtain_dep ⟨n,p,H,l,j,T,r,hn,hp,hq,hl,trial,_,succ,ht,mix,hr,_,rp,slots⟩ := rel
  obtain ⟨gp,safe⟩ := join_windows Z z₀ e₀ inj O ((bank T).mp ht) gen fn hp hr rp slots good
  exact ⟨n,p,H,l,hn,gp,hq,hl,trial,fun q gq => keep_old Z part mix succ (safe q gq)⟩

/-- The input trial n is fixed by the relay before the cutoff is
requested. Although continuation witnesses can vary with the
cutoff, the same n works for every digit on the old columns and
on the column installed for U. -/
theoremₛ uniform_tail (hw : M.IsOmega w) (part : Partition_d pairs w J)
    (O : Cond_order_d M D V D) (bank : Stock_d M w D V Q) (gen : Generic_d M D V D Ω)
    (fn : L.IsSetFunction (pairing z₀) F₀) (rel : Relay Z e₀ w D V Q E J x i Y U X₀ F₀)
    (good : ∀ d, M.mem d w → Outcome Z e₀ w Q E J x d Ω F₀) :
    Outcome Z e₀ w Q E J x w Ω X₀ ∧ Misses pairs w E J x U Ω := by
  obtain_dep ⟨n,p,H,l,j,T,r,hn,hp,hq,hl,trial,_,succ,ht,mix,hr,_,rp,slots⟩ := rel
  have joined d hd := join_windows Z z₀ e₀ inj O ((bank T).mp ht) gen fn hp hr rp slots (good d hd)
  have safe q (gq : Ω q) : Window_d pairs E J x n w j T q := by
    intro a ha k hk kn ka v hit
    obtain_dep ⟨d,kd,hd⟩ := hw.1.2 k hk
    exact (joined d hd).2 q gq a ha k ((kd k).mpr (.inr (fun _ => Iff.rfl))) kn ka v hit
  refine ⟨⟨n,p,H,l,hn,(joined n hn).1,hq,hl,trial,
    fun q gq => keep_old Z part mix succ (safe q gq)⟩,l,hl,n,hn,?_⟩
  intro q gq k hk kn kl v hit
  exact safe q gq l ((succ l).mpr (.inr (fun _ => Iff.rfl))) k hk kn kl v
    ((mix k v q).mpr (.inl ⟨kl,hit⟩))
end

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
