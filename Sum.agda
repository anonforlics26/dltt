{-# OPTIONS --safe #-}
module Sum where

open import Base
open import Bool

private
  variable
    ℓ ℓ' : Level



_⊕_ : (A B : ltyp ℓ) → ltyp ℓ
A ⊕ B = Σᵒ Boolᵒ 0 (λ {true → A ; false → B})

pattern inl x = (true , x)
pattern inr x = (false , x)


module _ {A B : ltyp ℓ} {Δ : sply ℓ} {a : A ．} where
  inl⊕ : Δ ⊩ a ∶ A
    → Δ ⊩ inl a ∶ A ⊕ B
  inl⊕ δ = unitl' _ ∘ δ

module _ {A B : ltyp ℓ} {Δ : sply ℓ} {b : B ．} where
  inr⊕ : Δ ⊩ b ∶ B
    → Δ ⊩ inr b ∶ A ⊕ B
  inr⊕ δ = unitl' _ ∘ δ



module _ {A B : ltyp ℓ} {C : (A ⊕ B) ⇒ ltyp} where
  case_have_else_ :
    (z : (A ⊕ B) ．)
    → ((x : A ．) → C (inl x) ．)
    → ((y : B ．) → C (inr y) ．)
    → C z ．
  case inl x have f else g = f x
  case inr y have f else g = g y


  module _
    {Δ Δ₀ Δ₁ : sply ℓ}
    {c : (x : A ．) → C (inl x) ．}
    {d : (y : B ．) → C (inr y) ．}
    where
    elim⊕ : {z : A ⊕ B ．}
      → Δ ⊩ z ∶ A ⊕ B
      → ({x : A ．} → (Δ₀ ⨾ x ∶ A ⊩ c x ∶ C (inl x)))
      → ({y : B ．} → (Δ₁ ⨾ y ∶ B ⊩ d y ∶ C (inr y)))
      → Δ ⨾ Δ₀ ^ ∣ fst z ∣ ⨾ Δ₁ ^ ∣ ¬ (fst z) ∣ ⊩ case z have c else d ∶ C z
    elim⊕ {z = inl x} δ δ₀ δ₁ = δ₀ {x} ∘ (id _ ⨾ᶠ (unitl _ ∘ δ) ∘ swap _ _ ∘ id _ ⨾ᶠ unitr _ ∘ id _ ⨾ᶠ unitr _)
    elim⊕ {z = inr y} δ δ₀ δ₁ = δ₁ {y} ∘ (id _ ⨾ᶠ (unitl _ ∘ δ) ∘ swap _ _  ∘ id _ ⨾ᶠ unitr _ ∘ id _ ⨾ᶠ unitl _)


