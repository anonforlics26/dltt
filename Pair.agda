{-# OPTIONS --safe #-}

module Pair where

open import Base

private
  variable
    ℓ ℓ' : Level



module _ {A : ltyp ℓ} {B : A ⇒ ltyp} {Δ₀ Δ₁ : sply ℓ} {m : ℕ} {a : A ．} {b : B a ．} where
  ⊗I : (Δ₀ ⊩ a ∶ A)
    → (Δ₁ ⊩ b ∶ B a)
    → Δ₀ ^ m ⨾ Δ₁ ⊩ (a , b) ∶ ⟨ x ∈ A ⟩^ m ⊗ B x
  ⊗I δ₀ δ₁ = ⊩^ m δ₀ ⨾ᶠ δ₁

module _  {A : ltyp (ℓ-suc ℓ)} {m : ℕ} {B : A ⇒ ltyp}
  {C : Σᵒ A m B ． → ltyp (ℓ-suc ℓ)}
  {Δ₀ Δ₁ : sply (ℓ-suc ℓ)}
  {p : Σᵒ A m B ．}
  {c : (x : A ．) (y : B x ．) → C (x , y) ．}
  where
  ⊗E :
    (Δ₀ ⊩ p ∶ ⟨ x ∈ A ⟩^ m ⊗ B x)
    → (f : {x : A ．} {y : B x ．}  → Δ₁ ⨾ (x ∶ A) ^ m ⨾ y ∶ B x ⊩ c x y ∶ C (x , y))
    → Δ₁ ⨾ Δ₀ ⊩ elimΣ c p ∶ C p
  ⊗E δ₀ δ₁ = δ₁ {p .fst} {p .snd} ∘ id _ ⨾ᶠ δ₀

module _  {A : ltyp (ℓ-suc ℓ)} {m : ℕ} {B : A ⇒ ltyp}
  {C : Σᵒ A m B ． → ltyp (ℓ-suc ℓ)}
  {Δ : sply (ℓ-suc ℓ)}
  {c : (x : A ．) (y : B x ．) → C (x , y) ．}
  where

  ⊗β : (f : {x : A ．} {y : B x ．}  → Δ ⨾ (x ∶ A) ^ m ⨾ y ∶ B x ⊩ c x y ∶ C (x , y))
    → {x : A ．} {y : B x ．} → Δ ⨾ (x ∶ A) ^ m ⨾ y ∶ B x ⊩ elimΣ c (x , y) ∶ C (x , y) --  c x y
  ⊗β δ {x} {y} = δ


module Σelimalreadyapplied {A B : ltyp (ℓ-suc ℓ)} {(x , y) : (A ⊗ B) ．} where
  swapᵒ :
    (x , y) ∶ (A ⊗ B) ⊩ (y , x) ∶ B ⊗ A
  swapᵒ = ⊗E {A = A} {m = 1} {λ _ → B} {C = λ _ → B ⊗ A} {Δ₀ = (x , y) ∶ (A ⊗ B)} {◇} (id _) (λ {x} {y} → ⊗I {A = B} {λ _ → A} (Varᵒ B y) (Varᵒ A x)
    ∘ swap _ _ ∘ (id _ ⨾ᶠ unitr' _ ∘ (unitr _ ⨾ᶠ id _ ∘ unitl _))) ∘  unitl' _

module _ {A B : ltyp (ℓ-suc ℓ)} {z : (A ⊗ B) ．} where
  sndᵒ : z ∶ (⟨ A ⟩^ 0 ⊗ B) ⊩ snd z ∶ B
  sndᵒ = ⊗E {A = A} {0} {λ _ → B} {C = λ _ → B} {z ∶ (⟨ A ⟩^ 0 ⊗ B)} {◇} {z} {λ _ y → y}
    (Varᵒ (⟨ A ⟩^ 0 ⊗ B) z) (λ {_} {y} → Varᵒ B y ∘ (unitl _ ∘ unitl _)) ∘ id ◇ ⨾ᶠ unitl' _

